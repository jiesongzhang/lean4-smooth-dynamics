module

public import Billiards.Signed

/-!
# Taking the square root of a nonnegative signed dyadic

The entire numerical calculation reduces to arithmetic on naturals.
The lower approximation has denominator 2ⁿ even when the input
dyadic is represented by a non-reduced difference of two numerators.
-/

@[expose] public section
namespace Billiards.Effective

def mul (x y : Number) : Number :=
  (x.1*y.1 + x.2.1*y.2.1, x.1*y.2.1 + x.2.1*y.1, x.2.2+y.2.2)

theorem real_mul (x y : Number) : real (mul x y) = real x * real y := by
  simp only [real,mul]
  push_cast
  rw [pow_add,mul_inv]
  ring

def root (x : Number) (n : ℕ) : Number :=
  (Nat.sqrt (((x.1-x.2.1) * (2^n)^2) / 2^x.2.2),0,n)

theorem sqrt_prim : Primrec Nat.sqrt := by
  refine Primrec.of_graph ⟨_,Primrec.id,Nat.sqrt_le_self⟩ ?_
  have h : PrimrecRel fun (n k : ℕ) ↦ k*k ≤ n ∧ n < (k+1)*(k+1) :=
    PrimrecPred.and (Primrec.nat_le.comp (Primrec.nat_mul.comp Primrec.snd Primrec.snd)
      Primrec.fst) (Primrec.nat_lt.comp Primrec.fst
        (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (Primrec.succ.comp Primrec.snd)))
  refine h.of_eq ?_
  intro n k
  rw [eq_comm,Nat.eq_sqrt]

variable {X : Type} [Primcodable X] {x y : X → Number} {n : X → ℕ}

theorem mul_comp (hx : Computable x) (hy : Computable y) :
    Computable (fun z ↦ mul (x z) (y z)) := by
  have a := Primrec.nat_add.to_comp
  have m := Primrec.nat_mul.to_comp
  have p := Computable.fst.comp hx
  have q := Computable.fst.comp (Computable.snd.comp hx)
  have r := Computable.fst.comp hy
  have s := Computable.fst.comp (Computable.snd.comp hy)
  exact (a.comp (m.comp p r) (m.comp q s)).pair
    ((a.comp (m.comp p s) (m.comp q r)).pair (a.comp (Computable.snd.comp (Computable.snd.comp hx))
      (Computable.snd.comp (Computable.snd.comp hy))))

theorem root_comp (hx : Computable x) (hn : Computable n) :
    Computable (fun z ↦ root (x z) (n z)) := by
  have p := Primrec.nat_sub.to_comp.comp (Computable.fst.comp hx)
    (Computable.fst.comp (Computable.snd.comp hx))
  have q := Coding.Effective.twoPow (Computable.snd.comp (Computable.snd.comp hx))
  have r := Coding.Effective.twoPow hn
  have m := Primrec.nat_mul.to_comp
  simp only [root,pow_two]
  exact (sqrt_prim.to_comp.comp (Primrec.nat_div.to_comp.comp (m.comp p (m.comp r r)) q)).pair
    ((Computable.const 0).pair hn)

theorem floor_root {a b : ℕ} (hb : 0 < b) {z : ℝ} (hz : 0 ≤ z)
    (he : z^2 * (b:ℝ) = a) :
    (Nat.sqrt (a/b):ℝ) ≤ z ∧ z < (Nat.sqrt (a/b):ℝ)+1 := by
  have hl := (Nat.le_div_iff_mul_le hb).mp (Nat.sqrt_le' (a/b))
  have hr := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_sqrt' (a/b))
  let k : ℝ := Nat.sqrt (a/b)
  have ha : k^2 * b ≤ (a:ℝ) := by unfold k; exact_mod_cast hl
  have hc : (a:ℝ) < (k+1)^2 * b := by unfold k; exact_mod_cast hr
  have h₀ : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [← he] at ha hc
  have h₁ := le_of_mul_le_mul_right ha h₀
  have h₂ := lt_of_mul_lt_mul_right hc h₀.le
  have hk : 0 ≤ k := by unfold k; positivity
  change k ≤ z ∧ z < k+1
  constructor <;> nlinarith

theorem root_error (x : Number) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) (he : z^2 = real x) :
    ‖real (root x n) - z‖ ≤ step n := by
  have hp : 0 < (2:ℝ)^x.2.2 := by positivity
  have hc : z^2 * 2^x.2.2 = (x.1:ℝ) - x.2.1 := by
    rw [he,real,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
  have h : x.2.1 ≤ x.1 := by
    have hk := (show (0:ℝ) ≤ z^2 * 2^x.2.2 by positivity).trans_eq hc
    exact_mod_cast sub_nonneg.mp hk
  have hs : (z * 2^n)^2 * (↑(2^x.2.2 : ℕ) : ℝ) = ↑((x.1-x.2.1)*(2^n)^2 : ℕ) := by
    rw [Nat.cast_mul,Nat.cast_sub h]
    push_cast
    rw [← hc]
    ring
  obtain ⟨hl,hu⟩ := floor_root (by positivity) (by positivity) hs
  simp only [real,root,Nat.cast_zero,sub_zero,Real.norm_eq_abs,step,abs_le]
  rw [le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),add_mul,neg_mul,
      inv_mul_cancel₀ (by positivity)]
    linarith
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),add_mul,inv_mul_cancel₀ (by positivity)]
    linarith

end Billiards.Effective
