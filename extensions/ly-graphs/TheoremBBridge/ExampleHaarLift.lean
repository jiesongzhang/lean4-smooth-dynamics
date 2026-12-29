import TheoremBBridge.ExampleHaarCode

/-!
# Subordinate labels on the two invariant graphs

The conull set in the graph is the section image of a measurable set
of typical base points. A sufficiently narrow graph tube projects into
the base atom and lies in the graph fast class at all noncritical cuts.
-/

open Filter Real Set MeasureTheory
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}
    {P : MeasurablePartition X}

theorem project_graph_tube (h : GraphProperties F (sectionMap i c) a b c)
    {r : ℝ} {x y : X} (hy : sectionMap i c y ∈ Tube F.toEquiv t r (sectionMap i c x)) :
    y ∈ Tube T t r x := by
  intro n
  have hn : dist (F.symm^[n] (sectionMap i c x)) (F.symm^[n] (sectionMap i c y)) ≤
      r * exp (-t * n) := hy n
  rw [backward_graph h,backward_graph h,Prod.dist_eq] at hn
  exact (max_le_iff.mp hn).1

theorem graph_subordinate (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (ht : 0 < t) (hu : t < log lam) (hne : t ≠ log c)
    (p : BasePartition haar T t P.index) {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
    {q : X → B} (hr : FastRefinement haar T F.toEquiv t (sectionMap i c) P.index q) :
    SubordinateMod (haar.map (sectionMap i c)) F.toEquiv t (q ∘ Prod.fst) := by
  have hme := MeasurableEmbedding.of_measurable_inverse h.continuous.measurable
    (isCompact_range h.continuous).isClosed.measurableSet measurable_fst
    (show Function.LeftInverse Prod.fst (sectionMap i c) from h.right_inverse)
  obtain ⟨Z,hz,hcode⟩ := hr.atoms
  obtain ⟨D,hD,hm,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hz)
  have hsub : Dᶜ ⊆ Z := fun _ hx => Classical.byContradiction fun hn => hx (hD hn)
  refine ⟨sectionMap i c '' Dᶜ,hme.measurableSet_image' hm.compl,hme.ae_map_iff.mpr ?_,
    hme.ae_map_iff.mpr ?_⟩
  · have hfull : ∀ᵐ x ∂haar, x ∈ Dᶜ := by
      simpa only [ae_iff, mem_compl_iff, not_not, ofPred_mem_eq] using hnull
    exact hfull.mono fun _ hx => mem_image_of_mem _ hx
  filter_upwards [hz,p.inner,p.leaf] with x hx hinner hleaf
  constructor
  · rintro _ ⟨y,hy,rfl⟩ he
    exact ((hcode x hx y (hsub hy)).mp he).2
  obtain ⟨r,hr',hs⟩ := hinner
  refine ⟨r,hr',?_⟩
  rintro _ ⟨hw,y,hy,rfl⟩
  have he := hs (project_graph_tube h hw)
  have hf := hleaf y he
  change q y = q x
  refine (hcode x hx y (hsub hy)).mpr ⟨he,?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (fast_threshold h ht.le hu x).mpr hlt ⟨y,hf,rfl⟩
  exact graph_tube_fast h hc hl hgt hu hf hw

end
end LedrappierYoung.CatModel
