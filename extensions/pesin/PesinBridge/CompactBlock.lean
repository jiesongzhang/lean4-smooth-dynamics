module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Compact subsets of measurable blocks
-/

@[expose] public section

open MeasureTheory Metric Set

namespace InvariantGraphs

/-- Almost every point of a measurable set is arbitrarily close to
a compact part of that set of positive measure. -/
theorem ae_positive_compact_patch {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {D : Set X} (hD : MeasurableSet D) :
    ∀ᵐ x ∂μ, x ∈ D → ∀ r : ℝ, 0 < r →
      ∃ A ⊆ ball x r ∩ D, IsCompact A ∧ 0 < μ A := by
  filter_upwards [(ae_restrict_iff' hD).mp
    (Measure.support_mem_ae (μ := μ.restrict D))] with x hx h r hr
  have hp := (Measure.mem_support_iff_forall x).mp (hx h)
    (ball x r) (ball_mem_nhds x hr)
  rw [Measure.restrict_apply isOpen_ball.measurableSet] at hp
  exact (isOpen_ball.measurableSet.inter hD).exists_lt_isCompact hp

end InvariantGraphs
