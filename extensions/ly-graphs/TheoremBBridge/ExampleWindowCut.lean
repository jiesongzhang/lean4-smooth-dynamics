import TheoremBBridge.ExampleEntropyCut
import PesinBridge.WindowCut

/-!
# Fast atoms with unchanged entropy loss at a stricter cut
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t τ r : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

open SmoothDynamics.Pesin

theorem refinement_shift {B : Type} [MeasurableSpace B]
    (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c < τ) (ht : τ < t) (hu : t < log lam)
    {P : MeasurablePartition X} {q : X → B}
    (hq : FastRefinement haar T F.toEquiv t (sectionMap i c) P.index q) :
    FastRefinement haar T F.toEquiv τ (sectionMap i c) P.index q := by
  obtain ⟨Z,hZ,hz⟩ := hq.atoms
  refine ⟨hq.meas,hq.refines,hq.increasing,Z,hZ,?_⟩
  intro x hx y hy
  rw [hz x hx y hy]
  exact and_congr_right fun _ => ⟨graph_cut h hc hl (hτ.trans ht).le (ht.trans hu) x y,
    graph_cut h hc hl hτ.le hu x y⟩

theorem sharp_cut (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c < τ) (ht : τ < t) (hu : t < log lam)
    [IsProbabilityMeasure (haar.map (sectionMap i c))]
    (hr : HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv τ r) :
    ∃ (P : MeasurablePartition X) (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B)
      (q : X → B), FastAtoms haar T t P ∧ NameGenerates haar T P.index ∧
      FiniteStep haar T P.index ∧ FastRefinement haar T F.toEquiv τ (sectionMap i c) P.index q ∧
      stepRate haar T P.index - stepRate haar T q = log lam - r := by
  have hct := hτ.trans ht
  have hpos := (log_pos hc).trans hct
  have hg := graph_raise h hc hl hτ.le ht.le hu hr
  obtain ⟨P,hP⟩ := cat_partition hpos hu
  obtain ⟨hfin,hrate⟩ := entropy_of_partition hpos hu hP
  have hleaf := hP.leaf (ae_of_all _ (tube_fast hpos hu))
  have hgen := nameGenerates_of_fast (f := T) ergodic_T.toMeasurePreserving
    continuous_T_symm.measurable P.measurable_index hP.increasing hpos hleaf
  have hp : BasePartition haar T t P.index :=
    ⟨P.measurable_index,hP.increasing,hleaf,hP.inner,
      (finiteStep_iff_bddAbove ergodic_T.measurable P.measurable_index).mp hfin,
      atom_support hpos hu hP⟩
  obtain ⟨B,mB,sB,q,hq⟩ := graph_refinement h hc hl hpos hu hp
  have hfac : Function.Semiconj Prod.fst F.toEquiv T := h.projection
  have hsec : Function.Semiconj (sectionMap i c) T F.toEquiv := fun x => (h.invariant x).symm
  have hcmp := hq.comparison ergodic_T.toMeasurePreserving continuous_T_symm.measurable
    F.continuous.measurable measurable_fst h.continuous.measurable
    h.right_inverse hfac hsec hpos hp.meas hp.increasing hp.leaf hp.bounded
  have hs : IncreasingSubordinate (haar.map (sectionMap i c)) F.toEquiv t (q ∘ Prod.fst) :=
    ⟨hcmp.measured,hcmp.increasing,graph_subordinate h hc hl hpos hu hct.ne' hp hq⟩
  have hstep := graph_stepRate (μ := haar) hq.meas measurable_fst h.continuous.measurable
    h.right_inverse ergodic_T.measurable hfac
  have h' := (hcmp.graphFinite.isLUB F.continuous.measurable hs.meas).unique (hg.all_labels hs)
  exact ⟨P,B,mB,sB,q,hP,hgen,hfin,refinement_shift h hc hl hτ ht hu hq,
    congrArg₂ (· - ·) hrate (hstep.trans h')⟩

end
end LedrappierYoung.CatModel
