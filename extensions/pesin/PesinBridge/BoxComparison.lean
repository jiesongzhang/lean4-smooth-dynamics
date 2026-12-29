import PesinBridge.BoxTransfer
import PesinBridge.FastBoxSweep
import PesinBridge.SmoothVolumeClass

/-!
# Local sufficient tests for the fast Fubini property

The two tests use opposite directions of the equivalence of volume
classes. The first pulls back a null set through the ambient chart.
The second compares a positive measure obtained by sweeping the plaques
with the original invariant probability.
-/

open Set Filter MeasureTheory Metric
open scoped NNReal MeasureTheory
namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ}

namespace FastBox

variable (b : FastBox μ f t k du) {x y : X} {s u : E(du)}

/-- It suffices to compare compact null sets from one reference slice,
or to control the mass of centers whose tubes hit a ball. -/
def Comparison : Prop :=
  (∃ s ∈ b.B, SliceTransfer (modelVol du) (modelVol (k-du)) b.A b.π b.ρ (b.label s)) ∨
  (∃ C : ℝ, ∀ z r, 0 < r →
    μ.real {x | x ∈ b.A ∧ ∃ y ∈ Tube f t b.R x, dist y z < r} ≤
      C * r ^ ((k : ℝ) - (du : ℝ)))

variable [IsFiniteMeasure μ]

/-- At full dimension the second test follows from total mass. -/
theorem comparison_of_full_dimension (hd : du = k) : b.Comparison := by
  refine Or.inr ⟨μ.real univ, fun z r _ => ?_⟩
  rw [show (k : ℝ) - (du : ℝ) = 0 by rw [hd, sub_self], Real.rpow_zero, mul_one]
  exact measureReal_mono (subset_univ _)

variable [BorelSpace X] [CompactSpace X]

theorem fastFubini_of_comparison (he : Ergodic f μ) (hi : Measurable f.symm)
    {L : ℝ≥0} (hl : LipschitzWith L f)
    (hvol : PositiveChartVolume μ k) (hcomp : b.Comparison) :
    FastFubini μ f t du := by
  rcases hcomp with ⟨s, hs, h⟩ | ⟨C, h⟩
  · exact b.fastFubini_of_transfer he hi hl hvol.measureClass.1 hs h
  · exact b.fastFubini_of_tube_bound he hi hl hvol.measureClass.2 h

end FastBox

end InvariantGraphs
