module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Relative errors for two sequences of linear maps

A bound at time zero propagates with exponential loss when each step
and its inverse along the chosen vectors have bounded growth. Comparing
vectors before normalizing keeps the estimate valid for zero vectors.
-/

@[expose] public section

namespace InvariantGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem relative_growth_left {A B D : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hD : 0 < D) (he : Real.exp D = 2 * B ^ 3)
    {p q : ℕ → E} {d : ℕ → ℝ} {U V : ℕ → E →L[ℝ] E}
    (hd : ∀ j, 0 ≤ d j) (hstep : ∀ j, d j ≤ B * d (j+1))
    (hp : ∀ j, p (j+1) = U j (p j)) (hq : ∀ j, q (j+1) = V j (q j))
    (hV : ∀ j, ‖V j‖ ≤ B) (hdiff : ∀ j, ‖U j - V j‖ ≤ B * d j)
    (hback : ∀ j, ‖p j‖ ≤ B * ‖p (j+1)‖)
    (h₀ : ‖p 0 - q 0‖ ≤ A * d 0 * ‖p 0‖) (j : ℕ) :
    ‖p j - q j‖ ≤ A * Real.exp (D * j) * d j * ‖p j‖ := by
  have hB₀ := zero_le_one.trans hB
  induction j with
  | zero => simpa using h₀
  | succ j ih =>
    let K := A * Real.exp (D * j)
    have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (by positivity))
    have h₁ : ‖U j (p j) - V j (p j)‖ ≤ B * (K * d j * ‖p j‖) := by
      rw [← sub_apply]
      refine ((U j - V j).le_opNorm _).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hdiff j).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (hd j) hK) hB₀)) (norm_nonneg _)
    have h₂ : ‖V j (p j) - V j (q j)‖ ≤ B * (K * d j * ‖p j‖) := by
      rw [← (V j).map_sub]
      exact ((V j).le_opNorm _).trans (mul_le_mul (hV j) ih (norm_nonneg _) hB₀)
    calc
      ‖p (j+1) - q (j+1)‖ ≤ B * (K * d j * ‖p j‖) + B * (K * d j * ‖p j‖) := by
        rw [hp, hq]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (V j (p j)) _).trans (add_le_add h₁ h₂)
      _ ≤ 2 * (B * (K * (B * d (j+1)) * (B * ‖p (j+1)‖))) := by
        rw [← two_mul]
        have hk := zero_le_one.trans hK
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left (hstep j) hk) (hback j) (norm_nonneg _)
            (mul_nonneg hk (mul_nonneg hB₀ (hd _)))) hB₀) zero_le_two
      _ = A * Real.exp (D * (↑(j+1 : ℕ) : ℝ)) * d (j+1) * ‖p (j+1)‖ := by
        rw [Nat.cast_add, Nat.cast_one, mul_add D, mul_one, Real.exp_add, he]
        unfold K
        ring

/-- One pair of constants gives both relative error bounds, uniformly
in the two sequences and their initial vectors. -/
theorem exists_relative_growth {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) :
    ∃ (A D : ℝ), 0 ≤ A ∧ 0 < D ∧
      ∀ (p q : ℕ → E) (d : ℕ → ℝ) (U V : ℕ → E →L[ℝ] E),
        (∀ j, 0 ≤ d j) → (∀ j, d j ≤ B * d (j+1)) →
        (∀ j, p (j+1) = U j (p j)) → (∀ j, q (j+1) = V j (q j)) →
        (∀ j, ‖U j‖ ≤ B) → (∀ j, ‖V j‖ ≤ B) →
        (∀ j, ‖U j - V j‖ ≤ B * d j) →
        (∀ j, ‖p j‖ ≤ B * ‖p (j+1)‖) → (∀ j, ‖q j‖ ≤ B * ‖q (j+1)‖) →
        ‖p 0 - q 0‖ ≤ C * d 0 * ‖p 0‖ → ‖p 0 - q 0‖ ≤ C * d 0 * ‖q 0‖ →
        ∀ j, ‖p j - q j‖ ≤ A * Real.exp (D * j) * d j * ‖p j‖ ∧
          ‖p j - q j‖ ≤ A * Real.exp (D * j) * d j * ‖q j‖ := by
  have hA : 1 ≤ C + 1 := le_add_of_nonneg_left hC
  have hl : 1 < 2 * B ^ 3 := by linarith [one_le_pow₀ hB (n := 3)]
  have he := Real.exp_log (zero_lt_one.trans hl)
  have hD := Real.log_pos hl
  refine ⟨C + 1, _, zero_le_one.trans hA, hD, ?_⟩
  intro p q d U V hd hstep hp hq hU hV hdiff hbp hbq hp₀ hq₀ j
  have hinit (v : E) : C * d 0 * ‖v‖ ≤ (C + 1) * d 0 * ‖v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right one_pos.le) (hd 0)) (norm_nonneg v)
  refine ⟨relative_growth_left hA hB hD he hd hstep hp hq hV hdiff hbp
    (hp₀.trans (hinit _)) j, ?_⟩
  rw [norm_sub_rev]
  rw [norm_sub_rev] at hq₀
  exact relative_growth_left hA hB hD he hd hstep hq hp hU
    (fun i => (norm_sub_rev _ _).trans_le (hdiff i)) hbq (hq₀.trans (hinit _)) j

/-- A forward bound on the scale converts the estimate for two scalar
sequences to an estimate for their successive increments. -/
theorem abs_increment_sub_le {A B D : ℝ} {a b d : ℕ → ℝ} (hA : 0 ≤ A)
    (hstep : ∀ j, d (j+1) ≤ B * d j)
    (h : ∀ j : ℕ, |a j - b j| ≤ A * Real.exp (D * j) * d j) (j : ℕ) :
    |(a (j+1) - a j) - (b (j+1) - b j)| ≤
      (A * Real.exp D * B + A) * Real.exp (D * j) * d j := by
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add ((h (j+1)).trans
    (mul_le_mul_of_nonneg_left (hstep j) (mul_nonneg hA (Real.exp_pos _).le)))
    (h j)).trans_eq ?_)
  rw [Nat.cast_add, Nat.cast_one, mul_add D, mul_one, Real.exp_add]
  ring

end InvariantGraphs
