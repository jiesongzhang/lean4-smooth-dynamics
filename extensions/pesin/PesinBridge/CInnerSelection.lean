module

public import PesinBridge.WindowSelection

/-!
# Choosing a long iterate to control the growth of actual distances

A pointwise upper bound on the derivative gives a local estimate for
each sufficiently long iterate at almost every point. Here we choose
one iterate and a common radius, paying for exceptions in the mean
logarithmic expansion. Only the resulting rate needs to be measurable.
-/

@[expose] public section

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal

namespace InvariantGraphs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MetricSpace X] [BorelSpace X] {f : X ≃ X} {K : ℝ≥0} {r u : ℝ}

/-- Local expansion at almost every point implies a measurable logarithmic
bound on a fixed neighborhood, with average less than any larger rate. -/
theorem inner_selection (hf : LipschitzWith K f) (hru : r < u)
    (hloc : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∀ᶠ y in 𝓝 x,
      dist (f^[m] x) (f^[m] y) ≤ Real.exp ((m : ℝ) * r) * dist x y) :
    ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ A : X → ℝ, Measurable A ∧
      Integrable A μ ∧ (∫ x, A x ∂μ) < u ∧ ∀ x y, dist x y < δ →
      dist (f^[m] x) (f^[m] y) ≤ Real.exp ((m : ℝ) * A x) * dist x y := by
  have h : Function.Semiconj (id : X → X) f f := fun _ => rfl
  have hloc' : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      dist (f^[m] x) (f^[m] y) ≤ Real.exp ((m : ℝ) * r) * dist x y ∨
      dist (f^[m] x) (f^[m] y) ≤ C * dist (0 : ℝ) 0 :=
    hloc.mono fun _ hx => hx.mono fun _ hm => ⟨1, one_pos, hm.mono fun _ hy => Or.inl hy⟩
  obtain ⟨m, hm, C, δ, _, hδ, A, hA, hint, hmean, _, hstep⟩ :=
    window_selection_signed (continuous_const (y := (0 : ℝ))) continuous_id h hf hru hloc'
  refine ⟨m, hm, δ, hδ, A, hA, hint, hmean, ?_⟩
  intro x y hxy
  rcases hstep x y hxy with hl | hl
  · exact hl
  · simp only [dist_self, mul_zero] at hl
    exact hl.trans (mul_nonneg (Real.exp_pos _).le dist_nonneg)

end InvariantGraphs
