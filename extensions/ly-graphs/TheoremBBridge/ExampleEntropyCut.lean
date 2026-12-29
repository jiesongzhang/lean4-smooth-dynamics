import TheoremBBridge.ExampleHaarPair
import TheoremBBridge.ExampleChartTail

/-!
# The graph entropy is constant above the selected rate

Moving the cut can change the ambient leaf. On the support of the
graph measure, however, the equivalence relation is unchanged.
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t τ r : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

theorem graph_cut (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c ≤ τ) (hu : t < log lam)
    (x y : X)
    (hy : sectionMap i c y ∈ FastLeaf F.toEquiv τ (sectionMap i c x)) :
    sectionMap i c y ∈ FastLeaf F.toEquiv t (sectionMap i c x) := by
  have hf := project_fast h (x := x) (z := sectionMap i c y) hy
  rw [h.right_inverse] at hf
  exact fast_of_defect_zero h hc hl hu (fast_subset_line ((log_pos hc).le.trans hτ) hf)
    (defect_zero_of_fast h hc hτ hy)

theorem graph_raise (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c ≤ τ) (ht : τ ≤ t) (hu : t < log lam)
    [IsProbabilityMeasure (haar.map (sectionMap i c))]
    (hr : HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv τ r) :
    HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv t r := by
  obtain ⟨Y,mY,hY,q,hq⟩ := hr.exists_label
  have hsub : SubordinateMod (haar.map (sectionMap i c)) F.toEquiv t q := by
    obtain ⟨S,hS,hs,ha⟩ := hq.sub
    have hm := (isCompact_range h.continuous).isClosed.measurableSet
    have hg := ae_map_mem_range (μ := haar) hm h.continuous.measurable.aemeasurable
    refine ⟨S ∩ range (sectionMap i c), hS.inter hm, hs.and hg, ?_⟩
    filter_upwards [ha,hg] with z hz hz'
    obtain ⟨x,rfl⟩ := hz'
    obtain ⟨R,hR,hsub⟩ := hz.2
    refine ⟨?_,R,hR,?_⟩
    · rintro _ ⟨hy,⟨y,rfl⟩⟩ he
      exact graph_cut h hc hl hτ hu x y (hz.1 _ hy he)
    rintro y ⟨hy,hyS,_⟩
    refine hsub ⟨fun j => (hy j).trans ?_, hyS⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ht) (Nat.cast_nonneg j))) hR.le
  have hq' : IncreasingSubordinate (haar.map (sectionMap i c)) F.toEquiv t q :=
    ⟨hq.meas,hq.increasing,hsub⟩
  have hF : MeasurePreserving F.toEquiv (haar.map (sectionMap i c)) (haar.map (sectionMap i c)) :=
    (haar_graph h).ergodic.toMeasurePreserving
  have hh := hr.all_labels hq
  have hfin := ((upperBound_finiteRates_iff hF.measurable hq.meas).mp hh.1).1
  rw [hh.unique (hfin.isLUB hF.measurable hq.meas)]
  exact hq'.entropy hF F.symm.continuous (((log_pos hc).trans_le hτ).trans_le ht) hfin

end
end LedrappierYoung.CatModel
