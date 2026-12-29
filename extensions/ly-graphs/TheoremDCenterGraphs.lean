import TheoremDProduct
import TheoremBBridge.CUTorusVolume

/-!
# Center graphs on the three-torus

One statement covers both signs. The choice of time direction is made
after fixing the graph. The additional smoothness hypothesis for exact
dimension refers to the original map in both cases.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open scoped Topology Manifold ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.RealPlane

namespace LedrappierYoung.Vertical
noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

open FlatTorus ProjectiveModel ProjectiveBundle

set_option maxHeartbeats 5000000 in
theorem theoremD_center_graphs (A : HyperbolicBlock) :
    ∃ ε > (0 : ℝ), ∀ f : Space ≃ₘ^2⟮I(3), I(3)⟯ Space, Near A f ε →
      ∃ (L : Fin 3 → ∀ x : Space, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        (∃ E, Nonempty (LineFrame FlatTorus.frame (C1PlusHolderDiffeo.ofContMDiffTwo f) E L)) ∧
        ∀ (μ : Measure Space) [IsProbabilityMeasure μ], Ergodic f μ →
          μ ≪ FlatTorus.lebesgue → lineExponent 3 μ f (L 1) ≠ 0 →
          let χ := lineExponent 3 μ f (L 1)
          let c := |χ|
          let a := if 0 < χ then lineExponent 3 μ f (L 2) else |lineExponent 3 μ f (L 0)|
          let T := if 0 < χ then f else f.symm
          let φ := graph (f := f.toEquiv) RealPlane.direction (hL 1)
          letI : IsProbabilityMeasure (μ.map φ) :=
            (Measure.isProbabilityMeasure_map_iff
              (torus_projective.bundle.graph_continuous (f := f.toEquiv)
                (hL 1)).measurable.aemeasurable).mpr inferInstance
          0 < c ∧ 2 * c < a ∧
          ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
          ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
          (∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
            (fun r => Real.log (arcAngleOsc T.toEquiv t
              (FlatTorus.frame.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) /
                Real.log r) (𝓝[>] 0) (𝓝 (1 - c/a))) ∧
          (∀ β : ℝ, IsContMDiffHolder I(3) I(3) 2 β f → 0 < β → β ≤ 1 →
            IntrinsicCenterLaw (μ.map φ) (torus_projective.one.diffeo T).toEquiv a c) := by
  obtain ⟨ε,hε,H⟩ := theoremD_product A
  refine ⟨ε,hε,?_⟩
  intro f hf
  obtain ⟨L,hL,hE,h⟩ := H f hf
  refine ⟨L,hL,hE,?_⟩
  intro μ hμ he hv hn
  obtain ⟨hw,hd⟩ := h μ
  obtain ⟨hp,hm⟩ := hd he ((FlatTorus.ac_iff μ).mpr hv)
  by_cases hs : 0 < lineExponent 3 μ f (L 1)
  · have hpos := hp hs
    simp only [ite_eq_left hs, abs_of_pos hs]
    exact ⟨hs,hw.ha,hpos.1,hpos.2.1,PositiveConclusion.angle FlatTorus.frame hpos,
      fun β hβ hb hb' => (hpos.2.2.2 β hβ hb hb').2⟩
  have ht := lt_of_le_of_ne (le_of_not_gt hs) hn
  have hneg := hm ht
  simp only [ite_eq_right hs]
  refine ⟨abs_pos.mpr hn,?_,hneg.1,hneg.2.1,NegativeConclusion.angle FlatTorus.frame hneg,
    fun β hβ hb hb' => (hneg.2.2.2 β hβ hb hb').2⟩
  rw [abs_of_neg ht]
  linarith [hw.ha_neg, neg_le_abs (lineExponent 3 μ f (L 0))]

end
end LedrappierYoung.Vertical
