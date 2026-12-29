import TheoremBBridge.CUAutomorphism
import TheoremBBridge.CUFinalAngle
import TheoremBBridge.CLJoint

/-!
# Center graphs, center circles and the unique splitting on the torus

The same three lines govern the geometric and measure-theoretic
conclusions. The interval of admissible cutoffs is determined by the
exponents. For almost every center, convergence is uniform on compact
subintervals of this entire gap. In particular the exceptional set
is independent of the cutoff.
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

private theorem exponent_pos {a c : ℝ} (hc : 0 < c) (ha : 2*c < a) : 0 < 1-c/a :=
  sub_pos.mpr ((div_lt_one (by linarith : 0 < a)).mpr (by linarith))

set_option maxHeartbeats 3200000 in
theorem theoremD_final (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hA : ∀ z ∈ spectrum ℂ (A.val.map (Int.cast : ℤ → ℂ)), ‖z‖ ≠ 1) :
    let B := HyperbolicBlock.ofGL A hA
    ∃ ε > (0 : ℝ), ∀ f : Space ≃ₘ^2⟮I(3), I(3)⟯ Space,
      firstJet f ∈ Metric.ball (firstJet (product B)) ε →
      ∃! L : Fin 3 → ∀ x : Space, Submodule ℝ (TangentSpace I(3) x),
        ∃ hL : ∀ i, InvariantTangentLine 3 f (L i),
          (∃ E, Nonempty (LineFrame FlatTorus.frame (C1PlusHolderDiffeo.ofContMDiffTwo f) E L)) ∧
          (∃ c, CenterCircles FlatTorus.frame f.toEquiv (L 1) 1 c ∧
            Center.Straightens FlatTorus.proj periods f.toEquiv (product B).toEquiv c) ∧
          (∃ u s : Space → ℝ → Space,
            Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) u (L 2)) ∧
            Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) s (L 0)) ∧
            Continuous (fun q : Space × ℝ => u q.1 q.2) ∧
            Continuous (fun q : Space × ℝ => s q.1 q.2) ∧
            Filled FlatTorus.frame cover (L 1) u ∧ Filled FlatTorus.frame cover (L 1) s) ∧
          ∀ (μ : Measure Space) [IsProbabilityMeasure μ], RateWindow μ f L ∧
            (Ergodic f μ → μ ≪ FlatTorus.lebesgue → lineExponent 3 μ f (L 1) ≠ 0 →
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
              (∀ᵐ x ∂μ, TendstoLocallyUniformlyOn
                (fun r t => Real.log (arcAngleOsc T.toEquiv t
                  (FlatTorus.frame.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
                    (hL 1)) x r) / Real.log r)
                (fun _ => 1 - c/a) (𝓝[>] 0) (Ioo c a)) ∧
              (∀ β : ℝ, IsContMDiffHolder I(3) I(3) 2 β f → 0 < β → β ≤ 1 →
                StrictCenterResult (μ.map φ) (torus_projective.one.diffeo T).toHomeomorph.toMeasurableEquiv a c ∧
                IntrinsicCenterLaw (μ.map φ) (torus_projective.one.diffeo T).toEquiv a c)) := by
  intro B
  obtain ⟨ε,hε,H⟩ := theoremD_center_circles B
  refine ⟨ε,hε,?_⟩
  intro f hf
  obtain ⟨L,hL,hE,hC,hS,h⟩ := H f ((near_iff_firstJet B f ε).mpr hf)
  refine ⟨L,⟨hL,hE,hC,hS,?_⟩,?_⟩
  · intro μ hμ
    obtain ⟨hw,hd⟩ := h μ
    refine ⟨hw,?_⟩
    intro he hv hn
    obtain ⟨hp,hm⟩ := hd he ((FlatTorus.ac_iff μ).mpr hv)
    by_cases hs : 0 < lineExponent 3 μ f (L 1)
    · have hpos := hp hs
      simp only [ite_eq_left hs,abs_of_pos hs]
      exact ⟨hs,hw.ha,hpos.1,hpos.2.1,
        simultaneous_angle (exponent_pos hs hw.ha) (PositiveConclusion.angle FlatTorus.frame hpos),
        hpos.2.2.2⟩
    have ht := lt_of_le_of_ne (le_of_not_gt hs) hn
    have hneg := hm ht
    have ha : 2 * |lineExponent 3 μ f (L 1)| < |lineExponent 3 μ f (L 0)| := by
      rw [abs_of_neg ht]
      linarith [hw.ha_neg,neg_le_abs (lineExponent 3 μ f (L 0))]
    simp only [ite_eq_right hs]
    exact ⟨abs_pos.mpr hn,ha,hneg.1,hneg.2.1,
      simultaneous_angle (exponent_pos (abs_pos.mpr hn) ha)
        (NegativeConclusion.angle FlatTorus.frame hneg),hneg.2.2.2⟩
  rintro K ⟨hK,_,_,_,hk⟩
  exact RateWindow.unique f hK hL (hk FlatTorus.lebesgue).1 (h FlatTorus.lebesgue).1

end
end LedrappierYoung.Vertical
