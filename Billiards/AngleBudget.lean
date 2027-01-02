module

public import Billiards.Precision

/-!
# Error bounds for the repeated-squaring algorithm on the unit circle

The normalized initial angle is approximated by a first-order polynomial.
Each squaring loses at most a factor of three while the error is at most
one. Every three halvings therefore gain at least one bit of precision.
-/

@[expose] public section
namespace Billiards.Effective
open Complex

def size (d : Number) : ℕ := d.1 + d.2.1
def rounds (d : Number) (n : ℕ) : ℕ := 3 * (2*size d + n)

theorem size_bound (d : Number) : |real d| ≤ 2^(size d) := by
  have hh : |(d.1:ℝ) - d.2.1| ≤ size d := by
    rw [abs_le,size,Nat.cast_add]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d.1,Nat.cast_nonneg (α := ℝ) d.2.1]
  have hp : ((2:ℝ)^d.2.2)⁻¹ ≤ 1 :=
    (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))
  rw [real,abs_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)^d.2.2)⁻¹)]
  refine (mul_le_of_le_one_right (abs_nonneg _) hp).trans (hh.trans ?_)
  exact_mod_cast (Nat.lt_two_pow_self (n := size d)).le

theorem round_budget (d : Number) (n : ℕ) :
    (3:ℝ)^(rounds d n) * |real d * step (rounds d n)|^2 ≤ step n := by
  let k := 2*size d + n
  have he : (3:ℝ)^(3*k) * (step (3*k))^2 ≤ step k := by
    rw [step,step,pow_mul (3:ℝ),pow_mul (2:ℝ) 3,← inv_pow,← pow_mul, Nat.mul_comm k 2,
      pow_mul,← mul_pow,← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    norm_num
  have hh : |real d|^2 ≤ 2^(2*size d) := by
    rw [Nat.mul_comm 2,pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (size_bound _) _
  rw [abs_mul,abs_of_pos (step_pos _),mul_pow,mul_left_comm]
  exact (mul_le_mul hh he (by positivity) (by positivity)).trans_eq
    (lipschitz_budget (2*size d) n)

theorem single_square {z w : ℂ} (hw : ‖w‖ = 1) (he : ‖z-w‖ ≤ 1) :
    ‖z^2-w^2‖ ≤ 3*‖z-w‖ := by
  have hz : ‖z‖ ≤ 2 := by
    have hh := norm_sub_le_norm_sub_add_norm_sub z w 0
    rw [sub_zero,sub_zero,hw] at hh
    linarith
  rw [sq_sub_sq,norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)

theorem repeated_square {z w : ℂ} (hw : ‖w‖ = 1) {ε : ℝ} (h : ‖z-w‖ ≤ ε) (m : ℕ)
    (he : 3^m * ε ≤ 1) :
    ‖z^(2^m:ℕ)-w^(2^m:ℕ)‖ ≤ 3^m * ε := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hh : 3^m * ε ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
        (Nat.le_succ _)) ((norm_nonneg _).trans h)).trans he
    rw [pow_succ (2:ℕ),pow_mul,pow_mul]
    refine (single_square (by rw [norm_pow,hw,one_pow]) ((ih hh).trans hh)).trans ?_
    rw [pow_succ' (3:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hh) (by norm_num)

theorem short_angle (d : Number) (n : ℕ) :
    let m := rounds d n
    let x := real d * step m
    ‖(1 + x * I)^(2^m:ℕ) - exp (real d * I)‖ ≤ step n := by
  intro m x
  have hh : (3:ℝ)^m * |x|^2 ≤ step n := round_budget d n
  have hn : step n ≤ 1 := (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hx : |x| ≤ 1 := by
    have ht := (le_mul_of_one_le_left (sq_nonneg |x|)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := m))).trans (hh.trans hn)
    nlinarith
  have he : ‖1 + x * I - exp (x*I)‖ ≤ |x|^2 := by
    rw [norm_sub_rev,← sub_sub]
    have hnorm : ‖(x:ℂ)*I‖ = |x| := by rw [norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs]
    rw [← hnorm]
    exact Complex.norm_exp_sub_one_sub_id_le (hnorm.trans_le hx)
  have hu : exp (x*I)^(2^m:ℕ) = exp (real d * I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    change (↑(2^m : ℕ) : ℂ) * (↑(real d * step m) * I) = _
    rw [← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul]
    have h₁ : (↑(2^m : ℕ) : ℝ) * (real d * step m) = real d := by
      rw [step]
      push_cast
      field_simp
    rw [h₁]
  have hmid := repeated_square (norm_exp_ofReal_mul_I x) he m (hh.trans hn)
  rw [hu] at hmid
  exact hmid.trans hh

end Billiards.Effective
