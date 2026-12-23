module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# From a block estimate to a one-step estimate

Subtract the present log-distance from its moving average over a block of
length `m`. The change of this bounded quantity corrects the prescribed
rate to a one-step coefficient. Its sum on any interval has only two
boundary terms.
-/

@[expose] public section

open Finset

namespace InvariantGraphs

/-- No block inequality has to hold globally. At any index satisfying it,
the same coefficients with controlled interval products give a one-step
bound. The product constant is fixed independently of both sequences. -/
theorem windowBlocking {m : ℕ} {B : ℝ} (hm : 0 < m) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v A : ℕ → ℝ, (∀ i, 0 < v i) →
      (∀ i, |Real.log (v i) - Real.log (v (i+1))| ≤ B) →
      ∃ L : ℕ → ℝ, (∀ i, 0 < L i) ∧
        (∀ i k : ℕ, i ≤ k → ∏ h ∈ Ico i k, L h ≤
          Real.exp (C + ∑ h ∈ Ico i k, A h)) ∧
        ∀ i, v i ≤ Real.exp ((m : ℝ) * A i) * v (i+m) → v i ≤ L i * v (i+1) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨2 * m * B, mul_nonneg (mul_pos zero_lt_two hm').le hB, ?_⟩
  intro v A hv hlog
  let g (i : ℕ) := Real.log (v i)
  let P (i : ℕ) := (∑ r ∈ range m, g (i+r)) / (m : ℝ) - g i
  have hdiff (i r : ℕ) : |g (i+r) - g i| ≤ r * B := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h : |g (i+(r+1)) - g (i+r)| ≤ B := by
        rw [← Nat.add_assoc, abs_sub_comm]
        exact hlog (i+r)
      refine (abs_sub_le _ (g (i+r)) _).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((r : ℝ) * B)]
      exact add_le_add h ih
  have hP (i : ℕ) : |P i| ≤ m * B := by
    have he : P i = (∑ r ∈ range m, (g (i+r) - g i)) / (m : ℝ) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hm'.ne']
    rw [he, abs_div, abs_of_pos hm', div_le_iff₀ hm']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_card_nsmul (range m) (fun r => |g (i+r) - g i|) ((m : ℝ) * B)
      (fun r hr => (hdiff i r).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hr).le) hB))
    rwa [card_range, nsmul_eq_mul, mul_comm (m : ℝ) ((m : ℝ) * B)] at h
  have hstep (i : ℕ) :
      P (i+1) - P i = (g (i+m) - g i) / (m : ℝ) + (g i - g (i+1)) := by
    have hs : (∑ r ∈ range m, g (i+1+r)) - (∑ r ∈ range m, g (i+r)) =
        g (i+m) - g i := by
      rw [← sum_sub_distrib]
      simpa only [Nat.add_zero, Nat.add_right_comm i 1 _, Nat.add_assoc] using
        sum_range_sub (fun r => g (i+r)) m
    unfold P
    rw [← hs]
    ring
  let L (i : ℕ) := Real.exp (A i + (P (i+1) - P i))
  refine ⟨L, fun i => Real.exp_pos _, ?_, ?_⟩
  · intro i k hik
    unfold L
    rw [← Real.exp_sum, Real.exp_le_exp, sum_add_distrib, sum_Ico_sub P hik]
    linarith only [(abs_le.mp (hP k)).2, (abs_le.mp (hP i)).1]
  · intro i h
    have hb := Real.log_le_log (hv i) h
    rw [Real.log_mul (Real.exp_pos _).ne' (hv _).ne', Real.log_exp] at hb
    have hr : -A i ≤ (g (i+m) - g i) / (m : ℝ) := by
      rw [le_div_iff₀ hm']
      unfold g
      linarith only [hb]
    apply (Real.log_le_log_iff (hv i) (mul_pos (Real.exp_pos _) (hv _))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (hv _).ne', Real.log_exp, hstep]
    unfold g at *
    linarith only [hr]

end InvariantGraphs
