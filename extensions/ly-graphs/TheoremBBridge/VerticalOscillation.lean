import TheoremBBridge.VerticalStrict
import TheoremBBridge.SlopeScale

/-!
# A strict dimension estimate from base oscillation alone

Given a projective model, the base and its invariant line frame, the
only additional condition here is the oscillation exponent of the
center line on the fast leaf. The observation may use any locally
equivalent angle metric.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking
open ProjectiveBundle

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    [MetricSpace N] [ChartedSpace E(5) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) ∞ N]
    [RiemannianBundle TX(5,N)] [IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)]
    [IsRiemannianManifold I(5) N]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {μ : Measure M} [IsProbabilityMeasure μ] {β t : ℝ}

open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc

namespace ProjectiveModel

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : SmoothFrame 3 M W} {A : M → H ≃L[ℝ] W}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

set_option maxHeartbeats 1800000 in
theorem strict_of_oscillation {Z : Type} [MetricSpace Z] {line : M → Z}
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (hf : IsContMDiffHolder I(3) I(3) 2 β f) (hb : 0 < β) (hb' : β ≤ 1)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (R : LineFrame Q (C1PlusHolderDiffeo.ofContMDiffTwo f) A L)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (ha : 2 * lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2))
    (hcut : lineExponent 3 μ f (L 2) - lineExponent 3 μ f (L 1) < t)
    (hta : t < lineExponent 3 μ f (L 2)) (D : AngleComparison A line)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toEquiv t line x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - lineExponent 3 μ f (L 1) / lineExponent 3 μ f (L 2)))) :
    let φ := graph (f := f.toEquiv) J (R.lines 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (R.lines 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := lineExponent 3 μ f (L 2)
    let c := lineExponent 3 μ f (L 1)
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      StrictCenterResult (μ.map φ) (P.one.diffeo f).toHomeomorph.toMeasurableEquiv a c := by
  obtain ⟨g,hg,hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(5) TX(5,N) := ⟨g,hg.continuous,hg'⟩
  have hac : lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2) := by linarith
  obtain ⟨b, hpos, hdist⟩ := P.centerChord_le R
  obtain ⟨angle, hang, hdiag, hl⟩ := D.scaled_limit hpos hdist
    (sub_pos.mpr ((div_lt_one (hc.trans hac)).mpr hac)) hlim
  exact P.bundle.strict_of_angle (T := (P.one.diffeo f).toHomeomorph.toMeasurableEquiv)
    (C1PlusHolderDiffeo.ofContMDiffTwo f) he hv (R.lines 2) (R.lines 1) hc ha
    (P.one.diffeo f).contMDiff (P.one.diffeo f).symm.contMDiff (P.chart_holder f hf hb hb')
    P.one.projection (P.one.diffeo_action f) hcut hta hang hdiag hl

end ProjectiveModel
end
end LedrappierYoung.Vertical
