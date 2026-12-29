module

public import SmoothDynamicsErgodic.ReturnWindow
import Mathlib.Tactic.Linarith

/-!
# Sublinear waiting times for visits

Shift every starting time by the same amount to reach the range of
validity of the multiplicative return windows. This also covers time zero.
-/

@[expose] public section

open Filter MeasureTheory

namespace InvariantGraphs

/-- Almost every orbit visits a positive-measure set within an affine
waiting time of arbitrarily small positive slope, from every start time. -/
theorem ae_sublinear_visits {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (he : Ergodic T μ)
    {A : Set X} (hm : MeasurableSet A) (hp : 0 < μ A) {δ : ℝ} (hd : 0 < δ) :
    ∀ᵐ x ∂μ, ∃ K : ℝ, ∀ n : ℕ, ∃ j : ℕ, T^[n+j] x ∈ A ∧ (j : ℝ) ≤ K + δ * n := by
  filter_upwards [SmoothDynamicsErgodic.ReturnWindow.ae_hit he hm hp] with x hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hx 1 (1 + δ) one_pos (lt_add_of_pos_right _ hd))
  let C := max N 0
  refine ⟨(1 + δ) * C, fun n => ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨m, hm₁, hm₂, hmA⟩ := hN (C + n)
    ((le_max_left N 0).trans (le_add_of_nonneg_right hn))
  rw [one_mul] at hm₁
  have hnm : n ≤ m := Nat.cast_le.mp ((le_add_of_nonneg_left (le_max_right N 0)).trans hm₁.le)
  refine ⟨m - n, by rwa [Nat.add_sub_of_le hnm], ?_⟩
  rw [Nat.cast_sub hnm]
  linarith only [hm₂]

end InvariantGraphs
