import TheoremBBridge.AmbientCombine

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting


/-- Simultaneous upper bounds for the product of word masses downstairs. -/
def BaseSeen {X : Type} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
    {T : X ≃ X} (ht : Measurable T) (hi : Measurable T.symm) (u v : ℝ) : Prop :=
  ∀ E : Set X, MeasurableSet E → 0 < μ E →
    ∃ (D : Set X) (p q : Block X) (s : ℝ), D ⊆ E ∧ MeasurableSet D ∧ 0 < μ D ∧ 0 < s ∧
    ∀ χ > 0, χ ≤ s → ∀ b, (u+v) * -χ < b → ∀ᵐ x ∂μ, x ∈ D → ∀ᶠ n in atTop,
      μ.real (seen D (centeredWord ht p.meas n) (scale (-χ) n) x) *
      μ.real (seen D (centeredWord hi q.meas n) (scale (-χ) n) x) ≤ scale b n

end InvariantGraphs.TwoSided.Counting
