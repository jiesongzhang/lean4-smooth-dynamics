module

public import PesinBridge.TubeMeasurable
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Separation.Regular

/-!
# A common transverse coordinate on a positive compact block

The projection only needs to be continuous on a compact chart domain.
A countable family of projections and rational radii suffice. We may
choose the same compact target neighborhood for all centers in the block
without choosing a measurable field of parametrizations.
-/

@[expose] public section

open Set TopologicalSpace Topology MeasureTheory Filter

namespace InvariantGraphs

variable {X U : Type*} [MetricSpace X] [MetricSpace U] {f : X ≃ X}
    {D : Set X} {p : X → U} {t : ℝ}

/-- Injectivity on a chart-restricted tube is a Borel test on its center. -/
theorem isGδ_injOn_tube_inter (hi : Continuous f.symm) (hD : IsCompact D)
    (hp : ContinuousOn p D) (t R : ℝ) :
    IsGδ {x | InjOn p (D ∩ Tube f t R x)} := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have ht := isClosed_tube hi t R
  have h₁ : IsClosed {z : X × D × D | (z.2.1 : X) ∈ Tube f t R z.1} :=
    ht.preimage (show Continuous (fun z : X × D × D => (z.1, (z.2.1 : X))) by fun_prop)
  have h₂ : IsClosed {z : X × D × D | (z.2.2 : X) ∈ Tube f t R z.1} :=
    ht.preimage (show Continuous (fun z : X × D × D => (z.1, (z.2.2 : X))) by fun_prop)
  have hc : IsClosed {z : X × D × D | p z.2.1 = p z.2.2} :=
    isClosed_eq (hp.domRestrict.comp (continuous_fst.comp continuous_snd))
      (hp.domRestrict.comp (continuous_snd.comp continuous_snd))
  have hd : IsClosed {z : X × D × D | (z.2.1 : X) = z.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  convert isGδ_fiber_subset (h₁.inter (h₂.inter hc)) hd.isGδ using 1
  ext x
  constructor
  · rintro h ⟨y,z⟩ ⟨hy,hz,hp'⟩
    exact h ⟨y.property, hy⟩ ⟨z.property, hz⟩ hp'
  · intro h y hy z hz hp'
    exact h (⟨y, hy.1⟩, ⟨z, hz.1⟩) ⟨hy.2, hz.2, hp'⟩

/-- Covering any fixed target set is a closed condition on the center. -/
theorem isClosed_subset_tube_projection (hi : Continuous f.symm) (hD : IsCompact D)
    (hp : ContinuousOn p D) (t R : ℝ) (B : Set U) :
    IsClosed {x | B ⊆ p '' (D ∩ Tube f t R x)} := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  have ht : IsClosed {z : X × D | (z.2 : X) ∈ Tube f t R z.1} :=
    (isClosed_tube hi t R).preimage
      (show Continuous (fun z : X × D => (z.1, (z.2 : X))) by fun_prop)
  have he : {x | B ⊆ p '' (D ∩ Tube f t R x)} =
      ⋂ u ∈ B, Prod.fst '' {z : X × D | (z.2 : X) ∈ Tube f t R z.1 ∧ p z.2 = u} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h u hu
      obtain ⟨y, ⟨hy, ht'⟩, rfl⟩ := h hu
      exact ⟨(x, ⟨y, hy⟩), ⟨ht', rfl⟩, rfl⟩
    · intro h u hu
      obtain ⟨⟨x, y⟩, ⟨hy, he⟩, rfl⟩ := h u hu
      exact ⟨y, ⟨y.property, hy⟩, he⟩
  rw [he]
  refine isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosedMap_fst_of_compactSpace _ (ht.inter (s₂ := {z : X × D | p z.2 = u}) ?_)
  exact isClosed_eq (hp.domRestrict.comp continuous_snd) continuous_const

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology U] {μ : Measure X} [IsFiniteMeasure μ] {π : ℕ → X → U}

/-- On one positive compact set, one projection works throughout
a common target patch. Every marked center projects into its interior. -/
theorem exists_projection_block (hi : Continuous f.symm) (hD : IsCompact D)
    (hpos : 0 < μ D) (hπ : ∀ i, ContinuousOn (π i) D)
    (hgood : ∀ᵐ x ∂μ, x ∈ D → ∃ i : ℕ, ∃ R : ℚ, 0 < (R : ℝ) ∧
      InjOn (π i) (D ∩ Tube f t (4 * R) x) ∧
      π i x ∈ interior (π i '' (D ∩ Tube f t R x))) :
    ∃ (i : ℕ) (R : ℝ) (A : Set X) (B : Set U), 0 < R ∧ A ⊆ D ∧ IsCompact A ∧
      0 < μ A ∧ IsCompact B ∧ ∀ x ∈ A, InjOn (π i) (D ∩ Tube f t (4 * R) x) ∧
        π i x ∈ interior B ∧ B ⊆ π i '' (D ∩ Tube f t R x) := by
  let S (i : ℕ) (R : {r : ℚ // 0 < (r : ℝ)}) (W : countableBasis U) :=
    ((π i) ⁻¹' W.val ∩ D) ∩ ({x | InjOn (π i) (D ∩ Tube f t (4 * R.val) x)} ∩
      {x | closure W.val ⊆ π i '' (D ∩ Tube f t R.val x)})
  have hcov : D ≤ᵐ[μ] ⋃ i, ⋃ R, ⋃ W, S i R W := by
    filter_upwards [hgood] with x hx hxd
    obtain ⟨i, R, hR, hinj, hx'⟩ := hx hxd
    obtain ⟨V, hV, hVc, hsub⟩ := exists_mem_nhds_isClosed_subset
      (mem_interior_iff_mem_nhds.mp hx')
    obtain ⟨W, hW, hxw, hWV⟩ := (isBasis_countableBasis U).mem_nhds_iff.mp hV
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨R, hR⟩, mem_iUnion.mpr
      ⟨⟨W, hW⟩, ⟨hxw, hxd⟩, hinj, (closure_minimal hWV hVc).trans hsub⟩⟩⟩
  have hsome : ∃ i R W, 0 < μ (S i R W) := by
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
  obtain ⟨A, hA, hc, hp⟩ := hm.exists_lt_isCompact hS
  refine ⟨i, R.val, A, closure W.val, R.property, fun x hx => (hA hx).1.2, hc, hp, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hp.ne'
    refine (hD.image_of_continuousOn (hπ i)).of_isClosed_subset isClosed_closure ?_
    exact (hA hx).2.2.trans (image_mono inter_subset_left)
  · intro x hx
    exact ⟨(hA hx).2.1, interior_maximal subset_closure hW (hA hx).1.1, (hA hx).2.2⟩

end InvariantGraphs
