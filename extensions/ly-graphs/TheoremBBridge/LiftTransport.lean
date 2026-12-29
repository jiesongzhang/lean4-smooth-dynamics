import ConditionalInvariance

/-!
# Conditional probabilities via a single measurable leaf inverse

The inverse used to transport the base conditional measures is chosen
before the increasing label. A common conull set of centers and a
leaf bijection suffice, even if the projection has many sheets globally.
-/

open MeasureTheory Filter Set InvariantGraphs ProbabilityTheory
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower

namespace LedrappierYoung

variable {X Y B D : Type} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace B] [MeasurableSpace D]
    [StandardBorelSpace D] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure Y} [IsProbabilityMeasure ν] {T : X ≃ X} {S : Y ≃ Y}
    {p : Y → X} {b : X → B} {d : Y → D} {L : Y → X → Y} {t : ℝ}

theorem transport_law (hp : Measurable p)
    (hL : Measurable (Function.uncurry L))
    (hl : ∀ᵐ z ∂ν, BijOn p (FastLeaf S t z) (FastLeaf T t (p z)) ∧
      ∀ y ∈ FastLeaf T t (p z), L z y ∈ FastLeaf S t z ∧ p (L z y) = y)
    (hd : IncreasingSubordinate ν S t d)
    (he : ∀ᵐ z ∂ν, (law ν d z).map p = law μ b (p z)) :
    ∀ᵐ z ∂ν, law ν d z = (law μ b (p z)).map (L z) := by
  obtain ⟨Z, _, hZ, hz⟩ := hd.sub
  filter_upwards [he, hl, hz, ae_ae_condExpKernel hd.meas.comap_le hZ,
    ae_same_label (μ := ν) hd.meas] with z heq hbij hsub hs hsame
  have hm : Measurable (L z) := hL.of_uncurry_left
  rw [← heq, Measure.map_map hm hp]
  symm
  refine (Measure.map_congr ?_).trans (Measure.map_id (μ := law ν d z))
  filter_upwards [hs, hsame] with w hw hw'
  have hmem := hsub.1 w hw hw'
  obtain ⟨hy, hpy⟩ := hbij.2 _ (hbij.1.mapsTo hmem)
  exact hbij.1.injOn hy hmem hpy

end LedrappierYoung
