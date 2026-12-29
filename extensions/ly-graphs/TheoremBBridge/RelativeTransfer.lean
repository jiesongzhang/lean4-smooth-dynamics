import TheoremBBridge.FactorLocal
import TheoremBBridge.BowenPullback

/-!
# Transfer of exact dimension through a nonneutral fiber

A limit of differences implies equivalence of existence of the two
local dimensions at corresponding points. The global theorem uses
the countable test for an image measure in the reverse implication.
-/

open MeasureTheory Filter Metric Set
open SmoothDynamics.LocalDimension SmoothDynamicsErgodic
open InvariantGraphs.LedrappierYoung
open scoped Topology

namespace LedrappierYoung

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} [IsProbabilityMeasure ν] {μ : Measure X} [IsProbabilityMeasure μ]
    {π : Y → X} {g : ℝ}

omit [BorelSpace Y] [BorelSpace X] in
theorem RelativePointwise.local_iff (h : RelativePointwise ν μ π g g)
    (hp : MeasurePreserving π ν μ) :
    ∀ᵐ y ∂ν, ∀ d : ℝ, HasLocalDimension ν y (d + g) ↔ HasLocalDimension μ (π y) d := by
  filter_upwards [h.limit, Measure.support_mem_ae,
    hp.quasiMeasurePreserving.ae (Measure.support_mem_ae (μ := μ))] with y hy hy₀ hx₀ d
  have hv : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < ν.real (ball y r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall y).mp hy₀ _
      (ball_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  have hu : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < μ.real (ball (π y) r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall (π y)).mp hx₀ _
      (ball_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  constructor
  · intro h
    refine ⟨hu, ?_⟩
    have hh := h.2.sub hy
    rw [add_sub_cancel_right] at hh
    exact hh.congr fun _ => sub_sub_cancel _ _
  · intro h
    refine ⟨hv, ?_⟩
    exact (h.2.add hy).congr fun _ => add_sub_cancel _ _

theorem RelativePointwise.exact_iff (h : RelativePointwise ν μ π g g)
    (hp : MeasurePreserving π ν μ) (d : ℝ) :
    Exact ν (d + g) ↔ Exact μ d := by
  constructor
  · intro hn
    apply InvariantGraphs.Bowen.exact_of_image_points hp
    filter_upwards [h.local_iff hp, hn.1] with y h₁ h₂
    exact (h₁ d).mp h₂
  · intro hm
    have hn : ∀ᵐ y ∂ν, HasLocalDimension ν y (d + g) := by
      filter_upwards [h.local_iff hp, hp.quasiMeasurePreserving.ae hm.1] with y h₁ h₂
      exact (h₁ d).mpr h₂
    exact ⟨hn, dimensions_of_exact hn⟩

end LedrappierYoung
