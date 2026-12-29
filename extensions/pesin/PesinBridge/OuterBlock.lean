module

public import PesinBridge.ProjectionBlock
import Mathlib.Topology.Separation.Regular

/-!
# A compact projection block with anchors in a possibly nonmeasurable set

A countable family of geometric tests suffices to select a positive
outer measure set of anchors. Its measurable envelope preserves every
positive measurable test within the compact block.
-/

@[expose] public section

open Set TopologicalSpace Topology MeasureTheory Filter

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A positive intersection with a measurable set supplies a compact
block in that set meeting the anchors in every positive measurable subset. -/
theorem exists_compact_anchors {H W : Set X} (hw : MeasurableSet W)
    (hp : 0 < μ (H ∩ W)) :
    ∃ A ⊆ W, IsCompact A ∧ 0 < μ A ∧
      ∀ C ⊆ A, MeasurableSet C → 0 < μ C → ∃ x ∈ C, x ∈ H := by
  have h : 0 < μ (toMeasurable μ H ∩ W) :=
    hp.trans_le (measure_mono (inter_subset_inter (subset_toMeasurable μ H) Subset.rfl))
  obtain ⟨A, hA, hc, ha⟩ := ((measurableSet_toMeasurable μ H).inter hw).exists_lt_isCompact h
  refine ⟨A, hA.trans inter_subset_right, hc, ha, ?_⟩
  intro C hC hm hpos
  have he : μ (H ∩ C) = μ C := by
    rw [← Measure.measure_toMeasurable_inter hm (measure_ne_top μ H),
      inter_eq_self_of_subset_right (hC.trans (hA.trans inter_subset_left))]
  obtain ⟨x, hx, hxc⟩ := nonempty_of_measure_ne_zero ((he.symm ▸ hpos : 0 < μ (H ∩ C)).ne')
  exact ⟨x, hxc, hx⟩

variable {V : Type*} [MetricSpace V] [SecondCountableTopology V]
    {f : X ≃ X} {D U : Set X} {π : ℕ → X → V} {G : ℕ → Set X} {t : ℝ}

/-- The common projection and the orbit-specific anchors are selected
together. Neither the candidate centers nor their labels need be measurable. -/
theorem exists_outer_projection_block (hi : Continuous f.symm) (hD : IsCompact D)
    (hpos : 0 < μ U) (hUD : U ⊆ D) (hπ : ∀ i, ContinuousOn (π i) D)
    (hgood : ∀ᵐ x ∂μ, x ∈ U → ∃ i : ℕ, x ∈ G i ∧ ∃ R : ℚ, 0 < (R : ℝ) ∧
      InjOn (π i) (D ∩ Tube f t (4 * R) x) ∧
      π i x ∈ interior (π i '' (D ∩ Tube f t R x))) :
    ∃ (i : ℕ) (R : ℝ) (A : Set X) (B : Set V), 0 < R ∧ A ⊆ D ∧ IsCompact A ∧
      0 < μ A ∧ IsCompact B ∧
      (∀ x ∈ A, InjOn (π i) (D ∩ Tube f t (4 * R) x) ∧
        π i x ∈ interior B ∧ B ⊆ π i '' (D ∩ Tube f t R x)) ∧
      (∀ C ⊆ A, MeasurableSet C → 0 < μ C → ∃ x ∈ C, x ∈ U ∩ G i) := by
  let S (i : ℕ) (R : {r : ℚ // 0 < (r : ℝ)}) (W : countableBasis V) :=
    ((π i) ⁻¹' W.val ∩ D) ∩ ({x | InjOn (π i) (D ∩ Tube f t (4 * R.val) x)} ∩
      {x | closure W.val ⊆ π i '' (D ∩ Tube f t R.val x)})
  have hcov : U ≤ᵐ[μ] ⋃ i, ⋃ R, ⋃ W, (U ∩ G i) ∩ S i R W := by
    filter_upwards [hgood] with x hx hxu
    obtain ⟨i, hg, R, hR, hinj, hx'⟩ := hx hxu
    obtain ⟨O, hO, hOc, hsub⟩ := exists_mem_nhds_isClosed_subset
      (mem_interior_iff_mem_nhds.mp hx')
    obtain ⟨W, hW, hxw, hWO⟩ := (isBasis_countableBasis V).mem_nhds_iff.mp hO
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨R, hR⟩, mem_iUnion.mpr
      ⟨⟨W, hW⟩, ⟨hxu, hg⟩, ⟨hxw, hUD hxu⟩, hinj, (closure_minimal hWO hOc).trans hsub⟩⟩⟩
  have hsome : ∃ i R W, 0 < μ ((U ∩ G i) ∩ S i R W) := by
    by_contra! h
    exact (hpos.trans_le (measure_mono_ae hcov)).ne'
      (measure_iUnion_null fun i => measure_iUnion_null fun R =>
        measure_iUnion_null fun W => nonpos_iff_eq_zero.mp (h i R W))
  obtain ⟨i, R, W, hS⟩ := hsome
  have hW := isOpen_of_mem_countableBasis W.property
  obtain ⟨O, hO, he⟩ := continuousOn_iff'.mp (hπ i) W.val hW
  have hm : MeasurableSet (S i R W) := by
    unfold S
    rw [he]
    exact (hO.measurableSet.inter hD.measurableSet).inter
      ((isGδ_injOn_tube_inter hi hD (hπ i) _ _).measurableSet.inter
        (isClosed_subset_tube_projection hi hD (hπ i) _ _ _).measurableSet)
  obtain ⟨A, hA, hc, hp, anchors⟩ := exists_compact_anchors hm hS
  refine ⟨i, R.val, A, closure W.val, R.property, fun x hx => (hA hx).1.2, hc, hp,
    ?_, ?_, anchors⟩
  · obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hp.ne'
    refine (hD.image_of_continuousOn (hπ i)).of_isClosed_subset isClosed_closure ?_
    exact (hA hx).2.2.trans (image_mono inter_subset_left)
  · intro x hx
    exact ⟨(hA hx).2.1, interior_maximal subset_closure hW (hA hx).1.1, (hA hx).2.2⟩

end InvariantGraphs
