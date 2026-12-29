import TheoremBBridge.VerticalModel
import CenterSmooth
import RenormalisationCLT.Pesin.RegularityReduction

/-!
# Exact dimension on the projective center graph

For a C² base diffeomorphism we construct the projectivized derivative
and the graph of its center line. A local chart Hölder estimate on the
induced map suffices. When both the bundle and the lift are C² this
estimate is automatic.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open scoped ContDiff
open RenormalisationCLT.Pesin

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    [MetricSpace N] [ChartedSpace E(5) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) 1 N]
    [RiemannianBundle TX(5,N)] [IsContinuousRiemannianBundle E(5) TX(5,N)]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {U C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {μ : Measure M} [IsProbabilityMeasure μ] {α : ℝ} {T : N ≃ᵐ N}

variable [IsRiemannianManifold I(5) N] {β : ℝ}

set_option maxHeartbeats 1000000 in
/-- Tangent equivariance suffices, without prescribing the graph, the
vertical spectrum, any entropy, or a submersion. -/
theorem ProjectiveBundle.center_result (P : ProjectiveBundle 5 3 proj J)
    (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U)
    (hT : ContMDiff I(5) I(5) 1 T) (hTi : ContMDiff I(5) I(5) 1 T.symm)
    (hu : ChartHolder 5 T β)
    (hp : ContMDiff I(5) I(3) 1 proj) (h : RayAction 3 T.toEquiv f.toHomeomorph.toEquiv J) :
    let φ := graph (f := f.toHomeomorph.toEquiv) J hC
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.graph_continuous (f := f.toHomeomorph.toEquiv) hC).measurable.aemeasurable).mpr inferInstance
    CenterResult (μ.map φ) T (lineExponent 3 μ f U) (lineExponent 3 μ f C) := by
  intro φ
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff
      (P.graph_continuous (f := f.toHomeomorph.toEquiv) hC).measurable.aemeasurable).mpr inferInstance
  obtain ⟨_, _, hb, hk, _, hg⟩ := P.center_volume f he hv hU hC hc (by linarith) hT hTi hp h
  have hφ : MeasurePreserving φ μ (μ.map φ) :=
    ⟨(P.graph_continuous (f := f.toHomeomorph.toEquiv) hC).measurable, rfl⟩
  obtain ⟨g, hg', hg''⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨g, hg'.continuous, hg''⟩
  exact center_of_rates (F := T) (T := f.toHomeomorph.toMeasurableEquiv)
    (b := lineExponent 3 μ f U + 2 * lineExponent 3 μ f C)
    he hT hTi f.holder.1 f.holder_symm.1 hp
    (P.semiconj f.holder.1 f.holder_symm.1 h) hφ
    (P.graph_semiconj hC f.holder.1 f.holder_symm.1 h)
    (P.graph_leftInverse (f := f.toHomeomorph.toEquiv) hC)
    hu (chartHolder_of_pesin f.holder f.β_pos f.β_le_one) hc ha (by linarith) hk hb hg

namespace ProjectiveModel

open ProjectiveBundle

set_option maxHeartbeats 1000000 in
/-- C² base with a local chart Hölder estimate on its projectivized derivative. -/
theorem center_result (P : ProjectiveModel 5 3 1 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U)
    (hu : ChartHolder 5 (P.diffeo f) β) :
    let φ := graph (f := f.toEquiv) J hC
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) hC).measurable.aemeasurable).mpr inferInstance
    CenterResult (μ.map φ) (P.diffeo f).toHomeomorph.toMeasurableEquiv
      (lineExponent 3 μ f U) (lineExponent 3 μ f C) :=
  P.bundle.center_result (T := (P.diffeo f).toHomeomorph.toMeasurableEquiv)
    (C1PlusHolderDiffeo.ofContMDiffTwo f) he hv hU hC hc ha
    (P.diffeo f).contMDiff (P.diffeo f).symm.contMDiff hu P.projection (P.diffeo_action f)

set_option maxHeartbeats 1000000 in
/-- For C³ base dynamics no regularity estimate is required on the lift. -/
theorem center_result_C3 [IsManifold I(5) 2 N]
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^3⟮I(3), I(3)⟯ M)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U) :
    let φ := graph (f := f.toEquiv) J hC
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) hC).measurable.aemeasurable).mpr inferInstance
    CenterResult (μ.map φ) (P.diffeo f).toHomeomorph.toMeasurableEquiv
      (lineExponent 3 μ f U) (lineExponent 3 μ f C) := by
  let g : M ≃ₘ^2⟮I(3), I(3)⟯ M :=
    ⟨f.toEquiv, f.contMDiff.of_le (by decide), f.symm.contMDiff.of_le (by decide)⟩
  exact P.bundle.center_result (T := (P.diffeo f).toHomeomorph.toMeasurableEquiv)
    (C1PlusHolderDiffeo.ofContMDiffTwo g) he hv hU hC hc ha
    ((P.diffeo f).contMDiff.of_le (by decide)) ((P.diffeo f).symm.contMDiff.of_le (by decide))
    (ChartHolder.of_contMDiff (P.diffeo f).contMDiff) (P.projection.of_le (by decide))
    (P.diffeo_action f)

end ProjectiveModel
end
end LedrappierYoung.Vertical
