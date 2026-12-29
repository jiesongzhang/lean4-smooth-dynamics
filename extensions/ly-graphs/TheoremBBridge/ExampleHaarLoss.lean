import TheoremBBridge.ExampleHaarDifference
import TheoremBBridge.ExampleHaarLift

/-!
# Entropy loss in the scalar graph examples

At each noncritical cut between zero and the positive base exponent,
the two increasing labels are subordinate and realize the intrinsic
partial entropies. Conditional agreement is equivalent to the cut
being strictly below the chosen vertical exponent.
-/

open Filter Real Set MeasureTheory
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

theorem graph_comparison (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (ht : 0 < t) (hu : t < log lam) (hne : t ≠ log c) :
    letI : IsProbabilityMeasure (haar.map (sectionMap i c)) := (haar_graph h).probability
    ∃ (P : MeasurablePartition X) (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B)
      (q : X × Plane → B),
      BasePartition haar T t P.index ∧ stepRate haar T P.index = log lam ∧
      IncreasingSubordinate (haar.map (sectionMap i c)) F.toEquiv t q ∧
      GraphComparison haar (haar.map (sectionMap i c)) T F.toEquiv Prod.fst
        (sectionMap i c) t P.index q ∧
      (labelLoss haar (haar.map (sectionMap i c)) T F.toEquiv P.index q = 0 ↔ t < log c) := by
  let : IsProbabilityMeasure (haar.map (sectionMap i c)) := (haar_graph h).probability
  obtain ⟨P,hP⟩ := cat_partition ht hu
  obtain ⟨hfin,hrate⟩ := entropy_of_partition ht hu hP
  have hp : BasePartition haar T t P.index :=
    ⟨P.measurable_index,hP.increasing,hP.leaf (ae_of_all _ (tube_fast ht hu)),
      hP.inner,(finiteStep_iff_bddAbove ergodic_T.measurable P.measurable_index).mp hfin,
      atom_support ht hu hP⟩
  obtain ⟨B,mB,sB,q,hq⟩ := graph_refinement h hc hl ht hu hp
  have hfac : Function.Semiconj Prod.fst F.toEquiv T := h.projection
  have hsec : Function.Semiconj (sectionMap i c) T F.toEquiv := fun x => (h.invariant x).symm
  have hcmp := hq.comparison ergodic_T.toMeasurePreserving continuous_T_symm.measurable
    F.continuous.measurable measurable_fst h.continuous.measurable
    h.right_inverse hfac hsec ht hp.meas hp.increasing hp.leaf hp.bounded
  exact ⟨P,B,mB,sB,q ∘ Prod.fst,hp,hrate,⟨hcmp.measured,hcmp.increasing,
    graph_subordinate h hc hl ht hu hne hp hq⟩,hcmp,
    hcmp.conditional.trans (conditional_threshold h hc hl ht hu hP)⟩

/-- The intrinsic fast entropy equals the base entropy below the selected
vertical exponent and is strictly smaller above it. -/
theorem graph_fast_entropy (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (ht : 0 < t) (hu : t < log lam) (hne : t ≠ log c) :
    letI : IsProbabilityMeasure (haar.map (sectionMap i c)) := (haar_graph h).probability
    ∃ r : ℝ, HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv t r ∧
      0 ≤ r ∧ r ≤ log lam ∧ (r = log lam ↔ t < log c) ∧ (r < log lam ↔ log c < t) := by
  let : IsProbabilityMeasure (haar.map (sectionMap i c)) := (haar_graph h).probability
  obtain ⟨P,B,mB,sB,q,_,hrate,hq,hcmp,heq⟩ := graph_comparison h hc hl ht hu hne
  have he : MeasurePreserving F.toEquiv (haar.map (sectionMap i c)) (haar.map (sectionMap i c)) :=
    (haar_graph h).ergodic.toMeasurePreserving
  have hr := hq.entropy he F.symm.continuous ht hcmp.graphFinite
  have hle := hcmp.nonneg
  rw [labelLoss,hrate,sub_nonneg] at hle
  rw [labelLoss,hrate,sub_eq_zero,eq_comm] at heq
  refine ⟨_,hr,?_,hle,heq,?_⟩
  · exact integral_nonneg fun _ => neg_nonneg.mpr
      (log_nonpos measureReal_nonneg measureReal_le_one)
  · exact ⟨fun hs => lt_of_le_of_ne (not_lt.mp (heq.not.mp hs.ne)) hne.symm,
      fun hgt => hle.lt_of_ne (heq.not.mpr hgt.not_gt)⟩

end
end LedrappierYoung.CatModel
