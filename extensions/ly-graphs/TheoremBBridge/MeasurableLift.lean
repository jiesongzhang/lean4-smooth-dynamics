import TheoremBBridge.EntropyCut
import PesinBridge.LiftLabel

/-!
# Lifting the base label by a measurable section

The relative tube condition is enough. Working on the image of a
conull set avoids any closed-graph assumption.
-/

open MeasureTheory Filter Set
open SmoothDynamics.FastLeaves InvariantGraphs
open scoped NNReal

namespace InvariantGraphs

variable {X Y A B : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [mA : MeasurableSpace A] [StandardBorelSpace A]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ X} {F : Y ≃ Y}
    {proj : Y → X} {φ : X → Y} {K : ℝ≥0} {t : ℝ}
    {a : X → A} {b : X → B}

omit [StandardBorelSpace A] [StandardBorelSpace B] [IsProbabilityMeasure μ] in
theorem FastRefinement.relative_graph (H : FastRefinement μ f F t φ a b)
    (hl : LipschitzWith K proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) (hfac : Function.Semiconj proj F f)
    (hinner : ∃ U : Set X, (∀ᵐ x ∂μ, x ∈ U) ∧
      ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ∩ U ⊆ {y | a y = a x}) :
    RelativeFastLabel (μ.map φ) F t (b ∘ proj) := by
  obtain ⟨Z, hZ, hz⟩ := H.atoms
  obtain ⟨U, hU, hu⟩ := hinner
  have hemb := hm.measurableEmbedding hid.injective
  refine ⟨φ '' (Z ∩ U), hemb.ae_map_iff.mpr ((hZ.and hU).mono fun _ hx => mem_image_of_mem φ hx),
    hemb.ae_map_iff.mpr ?_⟩
  filter_upwards [hZ, hu] with x hx hi
  constructor
  · rintro _ ⟨y, hy, rfl⟩ he
    rw [Function.comp_apply, Function.comp_apply, hid x, hid y] at he
    rw [← fastLeaf_eq]
    exact ((hz x hx y hy.1).mp he).2
  · obtain ⟨s, hs, ha⟩ := hi
    obtain ⟨r, hr, hp⟩ := exists_tube_mapsTo_of_factor hl hfac (φ x) t hs
    rw [hid x] at hp
    refine ⟨r, hr, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hyf hyt
    have hpy := hp hyt
    rw [hid y] at hpy
    rw [Function.comp_apply, Function.comp_apply, hid x, hid y]
    rw [← fastLeaf_eq] at hyf
    exact (hz x hx y hy.1).mpr ⟨ha ⟨hpy, hy.2⟩, hyf⟩

end InvariantGraphs
