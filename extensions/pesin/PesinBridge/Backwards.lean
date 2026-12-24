import PesinBridge.TubeGlobal

/-!
# From a positive measure set of tubes to entire fast leaves

Ergodicity provides arbitrarily late backward visits to a fixed block.
A point on the fast leaf enters the corresponding tube at every late
time, so forward invariance brings the point back into the target set.
-/

open Filter MeasureTheory Set

namespace InvariantGraphs

section Visits

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]

/-- Almost every backward orbit visits each prescribed positive measure
set arbitrarily late. No restriction to starting points in that set is needed. -/
theorem ae_frequently_backward_mem {F : X ≃ X} (he : Ergodic F ν) (hi : Measurable F.symm)
    {s : Set X} (hs : MeasurableSet s) (hpos : ν s ≠ 0) :
    ∀ᵐ z ∂ν, ∃ᶠ n : ℕ in atTop, F.symm^[n] z ∈ s := by
  let e : X ≃ᵐ X := ⟨F, he.measurable, hi⟩
  have hb : Ergodic F.symm ν := (show Ergodic e ν from he).symm
  let A := ⋃ k : ℕ, (F.symm^[k]) ⁻¹' s
  have hm : MeasurableSet A := MeasurableSet.iUnion fun k => hs.preimage (hi.iterate k)
  have hsub : F.symm ⁻¹' A ⊆ A := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (show F.symm x ∈ A from hx)
    exact mem_iUnion.mpr ⟨k + 1, hk⟩
  have hfull : ∀ᵐ x ∂ν, x ∈ A := by
    rcases hb.ae_empty_or_univ_of_preimage_ae_le hm.nullMeasurableSet hsub.eventuallySubset
      with hzero | huniv
    · exact (hpos (measure_mono_null (show s ⊆ A from fun _ hx =>
        mem_iUnion.mpr ⟨0, hx⟩) (ae_eq_empty.mp hzero))).elim
    · exact eventuallyEqSet_univ.mp huniv
  have hrec := hb.toMeasurePreserving.conservative.ae_forall_image_mem_imp_frequently_image_mem
    hs.nullMeasurableSet
  filter_upwards [hfull, hrec] with z hz hret
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz
  exact hret k hk

end Visits

variable {X : Type*} [MetricSpace X] {F : X ≃ X} {K : Set X} {t : ℝ}

/-- The return times are chosen for the center. Each point of its fast
leaf can then use a different sufficiently late return. -/
theorem fastLeaf_subset_of_tube_returns (ht : 0 ≤ t) (hK : MapsTo F K K)
    {R : ℝ} (hR : 0 < R) {z : X}
    (hret : ∃ᶠ n : ℕ in atTop, Tube F t R (F.symm^[n] z) ⊆ K) :
    FastLeaf F t z ⊆ K := by
  intro y hy
  obtain ⟨n, hs, hn⟩ := (hret.and_eventually (eventually_tube ht hR hy)).exists
  have h := hK.iterate n (hs hn)
  have hr : Function.LeftInverse (⇑F) (⇑F.symm) := F.apply_symm_apply
  rwa [hr.iterate n y] at h

/-- If a positive measure set of centers has some positive tube inside
a forward invariant set, almost every entire fast leaf lies in that set. -/
theorem ae_fastLeaf_subset_of_tube [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (he : Ergodic F ν) (hi : Measurable F.symm) (ht : 0 ≤ t) (hK : MapsTo F K K)
    (hm : ∀ R : ℝ, MeasurableSet {z | Tube F t R z ⊆ K})
    (hpos : ν {z | ∃ R : ℝ, 0 < R ∧ Tube F t R z ⊆ K} ≠ 0) :
    ∀ᵐ z ∂ν, FastLeaf F t z ⊆ K := by
  let s (q : {q : ℚ // 0 < (q : ℝ)}) := {z | Tube F t q.val z ⊆ K}
  have hblock : ν (⋃ q, s q) ≠ 0 := by
    intro hzero
    apply hpos
    refine measure_mono_null ?_ hzero
    rintro z ⟨R, hR, hsub⟩
    obtain ⟨q, hq, hqR⟩ := exists_rat_btwn hR
    refine mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
    intro y hy
    exact hsub fun i => (hy i).trans (mul_le_mul_of_nonneg_right hqR.le (Real.exp_pos _).le)
  obtain ⟨q, hq⟩ := exists_measure_pos_of_not_measure_iUnion_null hblock
  filter_upwards [ae_frequently_backward_mem he hi (hm q.val) hq.ne'] with z hz
  exact fastLeaf_subset_of_tube_returns ht hK q.property hz

end InvariantGraphs
