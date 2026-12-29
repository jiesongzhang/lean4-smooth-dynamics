import TheoremBBridge.ExampleHaarTracking
import TheoremBBridge.ExampleHaarSupport
import TheoremBBridge.ExampleHaarGraphs
import PesinBridge.MeasurableAnchor

/-!
# Coding the fast relation on a graph atom

Choose one measurable origin on almost every base atom. The limiting
height difference from this origin, together with the base label,
distinguishes exactly the fast classes in the atom. Taking past names
makes the resulting label increasing. Below the chosen vertical rate,
the base label itself already has this property.
-/

open Filter Real Set MeasureTheory
open scoped Topology
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin SmoothDynamics.FastLeaves

namespace LedrappierYoung.CatModel
noncomputable section
attribute [local irreducible] InvariantGraphs.ExampleCat.defect

variable {a b c t : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}
    {P : MeasurablePartition X}

private theorem defect_class (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hge : log c ≤ t) (hu : t < log lam)
    {z x y : X} (h₁ : ∃ u, E u z = x) (h₂ : ∃ v, E v z = y) :
    defect c z y = defect c z x ↔
    sectionMap i c y ∈ FastLeaf F.toEquiv t (sectionMap i c x) := by
  rw [← sub_eq_zero,defect_sub hc hl h₁ h₂]
  have hf : ∃ u, E u x = y := by
    obtain ⟨u,rfl⟩ := h₁
    obtain ⟨v,rfl⟩ := h₂
    exact ⟨v-u,by rw [E_add,sub_add_cancel]⟩
  exact ⟨fast_of_defect_zero h hc hl hu hf,defect_zero_of_fast h hc hge⟩

private theorem prod_backward (h : GraphProperties F (sectionMap i c) a b c)
    (x y : X) (hy : sectionMap i c y ∈ FastLeaf F.toEquiv t (sectionMap i c x)) :
    sectionMap i c (T.symm y) ∈ FastLeaf F.toEquiv t (sectionMap i c (T.symm x)) := by
  have hs (w : X) : sectionMap i c (T.symm w) = F.toEquiv.symm (sectionMap i c w) :=
    (backward_graph h 1 w).symm
  rwa [hs,hs,fastLeaf_eq,mem_symm_apply_iff,← fastLeaf_eq]

set_option maxHeartbeats 190000 in
theorem graph_refinement (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (ht : 0 < t) (hu : t < log lam)
    (p : BasePartition haar T t P.index) :
    ∃ (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B) (q : X → B),
      FastRefinement haar T F.toEquiv t (sectionMap i c) P.index q := by
  let R (x y : X) := sectionMap i c y ∈ FastLeaf F.toEquiv t (sectionMap i c x)
  rcases lt_or_ge t (log c) with hlt | hge
  · let U := {x | ∀ y, P.index y = P.index x → y ∈ FastLeaf T t x}
    refine ⟨ℕ → Bool,inferInstance,inferInstance,P.index,p.meas,le_rfl,p.increasing,
      U,p.leaf,fun x hx y _ => ⟨fun he => ⟨he,?_⟩,And.left⟩⟩
    exact (fast_threshold h ht.le hu x).mpr hlt ⟨y,hx y he,rfl⟩
  obtain ⟨z,hz,hgood⟩ := measurable_anchor p.meas p.leaf
  let U := {x | P.index (z (P.index x)) = P.index x ∧
    ∀ y, P.index y = P.index (z (P.index x)) → y ∈ FastLeaf T t (z (P.index x))}
  have hU : ∀ᵐ x ∂haar, x ∈ U := ae_of_ae_map p.meas.aemeasurable hgood
  let code (x : X) := (P.index x, defect c (z (P.index x)) x)
  have hp : Measurable (fun x : X => (z (P.index x),x)) := (hz.comp p.meas).prodMk measurable_id
  have hm : Measurable code :=
    p.meas.prodMk ((measurable_defect hc).comp hp)
  have heq (x : X) (hx : x ∈ U) (y : X) (_ : y ∈ U) :
      code y = code x ↔ P.index y = P.index x ∧ R x y := by
    simp only [code, Prod.mk.injEq]
    apply and_congr_right
    intro hy
    rw [hy]
    have h₁ := fast_subset_line ht.le (hx.2 x hx.1.symm)
    have h₂ := fast_subset_line ht.le (hx.2 y (hy.trans hx.1.symm))
    exact defect_class h hc hl hge hu h₁ h₂
  obtain ⟨B,mB,hB,q,Z,hq,hp,hinc,hZ,hR⟩ :=
    increasing_label_of_backward_relation (f := T) (μ := haar) (U := U) (R := R)
      (a := P.index) (c := code) continuous_T_symm.measurable
      ergodic_T.toMeasurePreserving p.meas hm hU heq p.increasing (prod_backward h)
  exact ⟨B,mB,hB,q,hq,hp,hinc,Z,hZ,hR⟩

end
end LedrappierYoung.CatModel
