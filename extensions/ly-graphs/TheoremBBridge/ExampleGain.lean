import TheoremBBridge.ExampleWindowCut
import TheoremBBridge.ExampleArea
import TheoremBBridge.ExampleVerticalBound
import PesinBridge.WindowOuter
import PesinBridge.LabelRateDiameter
import PesinBridge.WindowLimit

/-!
# Quantitative entropy gain for the projective Haar graphs

At a cut above the selected exponent, use the *selected* multiplier
in the mass estimate, even if the unused vertical rate is larger.
All distances are the ambient distances of the example.
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t τ r : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

open SmoothDynamics.GraphDimension

theorem gain_window (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c < τ)
    [IsProbabilityMeasure (haar.map (sectionMap i c))]
    (hr : HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv τ r)
    (v s D q : ℝ) (hv : max 0 (log c) < v) (hvs : v < s) (hτs : τ < s)
    (hsa : s < log lam) (hD : D < log lam - r) (hq : q < (1 / v - 1 / s) * D) :
    ENNReal.ofReal (2 + q) ≤ lowerHD (haar.map (sectionMap i c)) := by
  have hτ₀ := (log_pos hc).trans hτ
  obtain ⟨t,hst,hta⟩ := exists_between hsa
  obtain ⟨u,hbu,huv⟩ := exists_between (max_lt_iff.mp hv).2
  have hu := (log_pos hc).trans hbu
  have hτt := hτs.trans hst
  obtain ⟨e,he0,he'⟩ := exists_between
    (lt_min hu (lt_min (sub_pos.mpr huv)
      (lt_min (sub_pos.mpr (hvs.trans hst)) (sub_pos.mpr hτt))))
  obtain ⟨heu,hev,het,heτ⟩ :=
    (show e < u ∧ e < v-u ∧ e < t-v ∧ e < t-τ by simpa only [lt_min_iff] using he')
  obtain ⟨P,B,mB,hB,label,p,hgen,hfin,href,hrate⟩ := sharp_cut h hc hl hτ hτt hta hr
  obtain ⟨K,hK⟩ := cat_lip
  have hout := p.measurable_outer ergodic_T (hτ₀.trans hτt) hK
  have hsec : Function.Semiconj (sectionMap i c) T F.toEquiv := fun x => (h.invariant x).symm
  have htrack := (vertical_bound h hc hbu he0).tracking_of_outer (c := v)
    hout h.continuous hsec continuous_T_symm hτ₀ (by linarith only [heτ]) hu he0
    heu.le (by linarith only [hev]) (by linarith only [het])
  have htest := htrack.loss_test href ergodic_T hsec P.measurable_index p.increasing hgen hfin
    (hD.trans_eq hrate.symm)
  exact htest.dimension ergodic_T P.measurable_index p.increasing h.continuous.measurable
    LipschitzWith.prod_fst h.right_inverse (max_lt_iff.mp hv).1 hvs hq
    (ae_of_all haar haar_exponent) (p.diameter_blocks ergodic_T (hτ₀.trans hτs) hst)

/-- The entropy lower bound of Theorem A with the rate of this graph
instead of the maximum rate of the two-dimensional fiber. -/
theorem selected_gain (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c < τ) (hτa : τ < log lam)
    [IsProbabilityMeasure (haar.map (sectionMap i c))]
    (hr : HasFastEntropy (haar.map (sectionMap i c)) F.toEquiv τ r)
    (hr' : r < log lam) :
    ENNReal.ofReal (2 + (1 / log c - 1 / log lam) * (log lam - r)) ≤
      lowerHD (haar.map (sectionMap i c)) := by
  rcases lt_or_eq_of_le (le_top : lowerHD (haar.map (sectionMap i c)) ≤ ⊤) with hH|hH
  · exact (window_limit ((log_pos hc).trans hτ) hτa (hτ.trans hτa) (sub_pos.mpr hr')
      (by norm_num : (0:ℝ) ≤ 2) hH (gain_window h hc hl hτ hr)).2.1
  rw [hH]
  exact le_top

end
end LedrappierYoung.CatModel
