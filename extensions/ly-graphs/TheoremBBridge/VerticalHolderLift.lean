import TheoremBBridge.VerticalTangent
import TheoremBBridge.VerticalTheoremD

/-!
# The lifted center law at C^(2+β) regularity

The actual tangent map loses one derivative. Local sections of the
projectivization and its quotient map are C², so they preserve the local
Hölder exponent of the tangent map. Only the forward second derivative
needs a Hölder estimate.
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
namespace ProjectiveModel

section General

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle TX(k,M)]
    [MetricSpace N] [ChartedSpace E(d) N]
    {J : ∀ x : M, TangentSpace I(k) x → N} {proj : N → M}

variable {β : ℝ}

omit [RiemannianBundle TX(k,M)] in
theorem one (P : ProjectiveModel d k 2 proj J) : ProjectiveModel d k 1 proj J := by
  refine ⟨le_rfl, P.over, P.same_line, fun p hp => (P.smooth p hp).of_le P.regularity, ?_⟩
  intro z
  obtain ⟨s, hs, he⟩ := P.sections z
  exact ⟨s, hs.of_le P.regularity, he⟩

set_option maxHeartbeats 1200000 in
/-- The C^(2+β) assumption on the base gives a C^(1+β) projective map. -/
theorem holder (P : ProjectiveModel d k 2 proj J) (f : M ≃ₘ^2⟮I(k), I(k)⟯ M)
    (hf : IsContMDiffHolder I(k) I(k) 2 β f) (hb : 0 < β) (hb' : β ≤ 1) :
    IsC1PlusHolder I(d) I(d) β (P.one.diffeo f) := by
  apply isC1PlusHolder_iff_locHolderAt.mpr
  refine ⟨(P.one.diffeo f).contMDiff, fun z => ?_⟩
  obtain ⟨s, hs, he⟩ := P.sections z
  let T := tangentMap I(k) I(k) f
  have hT : Continuous T := f.contMDiff.continuous_tangentMap (by decide)
  have hinj := tangent_injective (f := f.toEquiv) (f.contMDiff.of_le (by decide))
    (f.symm.contMDiff.of_le (by decide)) (s z).1
  have hn : (T (s z)).2 ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr he.self_of_nhds.1
  have h1 := local_comp hs.continuousAt hb.le (local_two hs hb')
    (tangent_holder hf hb hb' (s z))
  have h2 := local_comp (f := T ∘ s) (hT.continuousAt.comp hs.continuousAt) hb.le h1
    (local_two (P.smooth _ hn) hb')
  have heq : onBundle k J ∘ T ∘ s =ᶠ[𝓝 z] (P.one.diffeo f : N → N) := by
    filter_upwards [he] with y hy
    exact ((P.one.diffeo_action f) _ _ hy.1).symm.trans
      (congrArg (P.one.diffeo f) hy.2)
  exact (local_congr heq h2).estimate

theorem chart_holder [IsManifold I(d) ∞ N] (P : ProjectiveModel d k 2 proj J)
    (f : M ≃ₘ^2⟮I(k), I(k)⟯ M) (hf : IsContMDiffHolder I(k) I(k) 2 β f)
    (hb : 0 < β) (hb' : β ≤ 1) : ChartHolder d (P.one.diffeo f) β :=
  chartHolder_of_pesin (P.holder f hf hb hb') hb hb'

end General

open ProjectiveBundle
variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    [MetricSpace N] [ChartedSpace E(5) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) ∞ N]
    [RiemannianBundle TX(5,N)] [IsContinuousRiemannianBundle E(5) TX(5,N)]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {U C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {μ : Measure M} [IsProbabilityMeasure μ] {β : ℝ} [IsRiemannianManifold I(5) N]


set_option maxHeartbeats 1200000 in
/-- Intrinsic center result for a C^(2+β) base. The lifted system is
constructed here. No lift, invariant measure on the lift, projected flag,
vertical rate, stable line or graph regularity bound is an input. -/
theorem center_result_holder (P : ProjectiveModel 5 3 2 proj J)
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (hf : IsContMDiffHolder I(3) I(3) 2 β f) (hb : 0 < β) (hb' : β ≤ 1)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U) :
    let φ := graph (f := f.toEquiv) J hC
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.one.bundle.graph_continuous (f := f.toEquiv) hC).measurable.aemeasurable).mpr inferInstance
    CenterResult (μ.map φ) (P.one.diffeo f).toHomeomorph.toMeasurableEquiv
      (lineExponent 3 μ f U) (lineExponent 3 μ f C) :=
  P.one.center_result f he hv hU hC hc ha (P.chart_holder f hf hb hb')

end ProjectiveModel
end
end LedrappierYoung.Vertical
