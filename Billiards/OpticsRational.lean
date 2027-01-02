module

public import Billiards.OpticsParabola

@[expose] public section

/-!
# Rational normalization with a certified relative error

The executable part of a Jacobi sweep needs only rational arithmetic
and integer square root. Rounding lengths upwards keeps every computed
normal in the closed unit ball, even for a zero vector.
-/

namespace Billiards.Optics.Rational

abbrev Vec := ℚ × ℚ

def square (x : Vec) : ℚ := x.1^2 + x.2^2

def index (n : ℕ) (x : Vec) : ℕ :=
  Nat.sqrt ⌊((2:ℚ)^n)^2 * square x⌋₊

def upper (n : ℕ) (x : Vec) : ℚ := ((index n x : ℚ)+1) / 2^n

def unit (n : ℕ) (x : Vec) : Vec := (upper n x)⁻¹ • x

theorem upper_pos (n : ℕ) (x : Vec) : 0 < upper n x := by
  unfold upper
  positivity

theorem index_bound (n : ℕ) (x : Vec) :
    (index n x : ℚ)^2 ≤ ((2:ℚ)^n)^2 * square x ∧
    ((2:ℚ)^n)^2 * square x < ((index n x : ℚ) + 1)^2 := by
  let r := ((2:ℚ)^n)^2 * square x
  have hr : 0 ≤ r := by unfold r square; positivity
  have hb : index n x ^ 2 ≤ ⌊r⌋₊ := Nat.sqrt_le' _
  have ha : ⌊r⌋₊ < (index n x + 1)^2 := Nat.lt_succ_sqrt' _
  constructor
  · exact le_trans (by exact_mod_cast hb : (index n x : ℚ)^2 ≤ (⌊r⌋₊:ℚ)) (Nat.floor_le hr)
  · exact lt_of_lt_of_le (Nat.lt_floor_add_one r)
      (by exact_mod_cast (Nat.succ_le_of_lt ha) :
        (⌊r⌋₊:ℚ)+1 ≤ ((index n x : ℚ)+1)^2)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def value (f : Frame E) (x : Vec) := f.coord x.1 x.2

def precision (n : ℕ) := (1:ℝ) / 2^n

theorem precision_pos (n : ℕ) : 0 < precision n := by unfold precision; positivity

theorem square_value (f : Frame E) (x : Vec) :
    (square x : ℝ) = ‖value f x‖^2 := by
  rw [value, Frame.coord_square,square]
  push_cast
  rfl

theorem upper_bound (f : Frame E) (n : ℕ) (x : Vec) :
    ‖value f x‖ ≤ (upper n x : ℝ) ∧
    (upper n x : ℝ) ≤ ‖value f x‖ + precision n := by
  have h := index_bound n x
  have hl : (index n x : ℝ)^2 ≤ ((2:ℝ)^n)^2 * (square x:ℝ) := by exact_mod_cast h.1
  have hu : ((2:ℝ)^n)^2 * (square x:ℝ) < ((index n x : ℝ) + 1)^2 := by exact_mod_cast h.2
  rw [square_value f, ← mul_pow] at hl hu
  have ha : (index n x:ℝ) ≤ 2^n * ‖value f x‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hl
  have hb : 2^n * ‖value f x‖ < (index n x:ℝ) + 1 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp hu
  unfold upper precision
  push_cast
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)]
    linarith
  · rw [add_div]
    exact add_le_add ((div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr (by linarith)) le_rfl

theorem value_add (f : Frame E) (x y : Vec) :
    value f (x+y) = value f x + value f y := by
  simp only [value,Frame.coord,Prod.fst_add,Prod.snd_add,Rat.cast_add,add_smul]
  abel

theorem value_sub (f : Frame E) (x y : Vec) :
    value f (x-y) = value f x - value f y := by
  simp only [value,Frame.coord,Prod.fst_sub,Prod.snd_sub,Rat.cast_sub,sub_smul]
  abel

theorem value_mul (f : Frame E) (a : ℚ) (x : Vec) :
    value f (a • x) = (a:ℝ) • value f x := by
  simp [value,Frame.coord,smul_add,smul_smul]

@[simp] theorem value_zero (f : Frame E) : value f 0 = 0 := by simp [value,Frame.coord]

theorem value_recover (f : Frame E) (n : ℕ) (x : Vec) :
    (upper n x : ℝ) • value f (unit n x) = value f x := by
  rw [unit, value_mul, Rat.cast_inv, smul_smul,
    mul_inv_cancel₀ (show (upper n x : ℝ) ≠ 0 by exact_mod_cast (upper_pos n x).ne'), one_smul]

theorem unit_norm (f : Frame E) (n : ℕ) (x : Vec) :
    ‖value f (unit n x)‖ ≤ 1 := by
  have h := congrArg norm (value_recover f n x)
  have hu : 0 < (upper n x:ℝ) := by exact_mod_cast upper_pos n x
  rw [norm_smul,Real.norm_eq_abs, abs_of_pos hu] at h
  apply le_of_mul_le_mul_left _ hu
  rw [mul_one,h]
  exact (upper_bound f n x).1

theorem unit_error (f : Frame E) (n : ℕ) (x : Vec) {p : E} (hp : (1:ℝ)/2 ≤ ‖p‖) :
    ‖dir p - value f (unit n x)‖ ≤ 4*‖p-value f x‖ + 2*precision n := by
  have he : ‖p‖ • (dir p - value f (unit n x)) =
      p - value f x + ((upper n x : ℝ) - ‖p‖) • value f (unit n x) := by
    rw [smul_sub, rescale_dir, sub_smul, value_recover]
    abel
  have hu := upper_bound f n x
  have hs : |(upper n x:ℝ) - ‖p‖| ≤ ‖p - value f x‖ + precision n := by
    have ht := abs_norm_sub_norm_le p (value f x)
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp ht,precision_pos n]
  have hm := norm_add_le (p - value f x) (((upper n x:ℝ) - ‖p‖) • value f (unit n x))
  rw [← he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at hm
  have hc := mul_le_of_le_one_right (abs_nonneg ((upper n x:ℝ)-‖p‖)) (unit_norm f n x)
  linarith [mul_le_mul_of_nonneg_right hp (norm_nonneg (dir p - value f (unit n x)))]

end
end Billiards.Optics.Rational
