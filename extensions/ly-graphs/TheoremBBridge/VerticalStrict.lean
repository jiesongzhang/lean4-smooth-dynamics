import TheoremBBridge.VerticalPesin
import CenterOrbits

/-!
# Strict entropy deficit from angular roughness

The lift may be specified just by its equivariance on nonzero vectors.
The two invariant lines on the base determine the fast cut and the full
vertical growth estimate used in the C¹ strict dimension argument.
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


variable {U C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {α : ℝ} {T : N ≃ᵐ N} {angle : M → M → ℝ}

set_option maxHeartbeats 1700000 in
/-- A comparison with the graph distance and the leaf angle exponent
give the strict deficit and the lower box bound. -/
theorem ProjectiveBundle.strict_of_angle (P : ProjectiveBundle 5 3 proj J)
    (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U)
    (hT : ContMDiff I(5) I(5) 1 T) (hTi : ContMDiff I(5) I(5) 1 T.symm)
    (hu : ChartHolder 5 T β)
    (hp : ContMDiff I(5) I(3) 1 proj) (h : RayAction 3 T.toEquiv f.toHomeomorph.toEquiv J)
    (hcut : lineExponent 3 μ f U - lineExponent 3 μ f C < t) (hta : t < lineExponent 3 μ f U)
    (hang : ∀ x y, angle x y ≤ dist (graph (f := f.toHomeomorph.toEquiv) J hC x)
      (graph (f := f.toHomeomorph.toEquiv) J hC y))
    (hdiag : ∀ x, 0 ≤ angle x x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (angleOsc
      (fun x r => leafBall f.toHomeomorph.toEquiv t r x) angle x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - lineExponent 3 μ f C / lineExponent 3 μ f U))) :
    let φ := graph (f := f.toHomeomorph.toEquiv) J hC
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.graph_continuous (f := f.toHomeomorph.toEquiv) hC).measurable.aemeasurable).mpr inferInstance
    let a := lineExponent 3 μ f U
    let c := lineExponent 3 μ f C
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      StrictCenterResult (μ.map φ) T a c := by
  obtain ⟨g,hg,hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(5) TX(5,N) := ⟨g,hg.continuous,hg'⟩
  have hac : lineExponent 3 μ f C < lineExponent 3 μ f U := by linarith
  obtain ⟨_, _, hb, _, hvert, _⟩ := P.center_volume f he hv hU hC hc hac hT hTi hp h
  have hfast := hb.center_cut f he hc ha (by linarith : lineExponent 3 μ f C < t) hta
  obtain ⟨gain, box⟩ := dimension_of_leaf_angle_limit f T.toEquiv μ he (by linarith) hta hfast hv
    hT hTi hp (P.graph_continuous (f := f.toHomeomorph.toEquiv) hC)
    (P.graph_semiconj hC f.holder.1 f.holder_symm.1 h)
    (P.graph_leftInverse (f := f.toHomeomorph.toEquiv) hC) hc hac hcut
    (hvert.mono fun _ hx => hx.growth) hang hdiag hlim
  norm_num only [Nat.cast_ofNat] at gain box
  exact ⟨gain, box, (P.center_result f he hv hU hC hc ha hT hTi hu hp h).strict gain⟩

end
end LedrappierYoung.Vertical
