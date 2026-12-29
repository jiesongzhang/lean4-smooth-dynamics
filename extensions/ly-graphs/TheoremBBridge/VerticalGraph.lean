import TheoremBBridge.VerticalProjective
import TheoremBBridge.SpectrumVolumePure

/-!
# The graph of an invariant line

On the ambient projective bundle a continuous invariant tangent line defines
a canonical graph. Its section, equivariance and ergodicity are consequences
of the one-step derivative action. No orientation is required.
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

namespace ProjectiveBundle

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle TX(k,M)]
    [MetricSpace N] [ChartedSpace E(d) N]
    {J : ∀ x : M, TangentSpace I(k) x → N} {proj : N → M}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I(k) x)}
    {f : M ≃ M} {F : N ≃ N}

/-- Graph of the line. The value is independent of the representative. -/
def graph (J : ∀ x : M, TangentSpace I(k) x → N)
    (hL : InvariantTangentLine k f L) (x : M) : N :=
  J x (hL.nontrivial x).choose

theorem graph_eq (P : ProjectiveBundle d k proj J) (hL : InvariantTangentLine k f L)
    {x : M} {v : TangentSpace I(k) x} (hv : v ∈ L x) (hn : v ≠ 0) :
    graph J hL x = J x v := by
  obtain ⟨hw, hw'⟩ := (hL.nontrivial x).choose_spec
  apply (P.same_line hw' hn).mpr
  apply Submodule.mem_span_singleton.mp
  rw [← hL.span hv hn]
  exact hw

theorem graph_leftInverse (P : ProjectiveBundle d k proj J) (hL : InvariantTangentLine k f L) :
    Function.LeftInverse proj (graph J hL) :=
  fun x => P.over x _ (hL.nontrivial x).choose_spec.2

theorem graph_continuous (P : ProjectiveBundle d k proj J) (hL : InvariantTangentLine k f L) :
    Continuous (graph J hL) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨v, hcont, hv⟩ := hL.local_span x
  have hs := (P.smooth (⟨x, v x⟩ : TangentBundle I(k) M) hv.self_of_nhds.1).continuousAt
  apply (hs.comp (f := fun y => (⟨y, v y⟩ : TangentBundle I(k) M)) hcont).congr_of_eventuallyEq
  filter_upwards [hv] with y hy
  exact P.graph_eq hL (v := v y) (by rw [hy.2]; exact Submodule.mem_span_singleton_self _) hy.1

theorem graph_semiconj (P : ProjectiveBundle d k proj J) (hL : InvariantTangentLine k f L)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm)
    (h : RayAction k F f J) : Function.Semiconj (graph J hL) f F := by
  intro x
  obtain ⟨v, hv, hn⟩ := hL.nontrivial x
  rw [P.graph_eq hL hv hn, h x v hn]
  exact P.graph_eq hL (hL.invariant x _ hv)
    ((map_ne_zero_iff _ (tangent_injective hf hi _)).mpr hn)

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    {μ : Measure M}

theorem graph_projection (P : ProjectiveBundle d k proj J)
    (hL : InvariantTangentLine k f L) (hp : Continuous proj) (μ : Measure M) :
    MeasurePreserving proj (μ.map (graph J hL)) μ := by
  refine ⟨hp.measurable, ?_⟩
  rw [Measure.map_map hp.measurable (P.graph_continuous hL).measurable,
    (P.graph_leftInverse hL).id, Measure.map_id]

theorem graph_ergodic (P : ProjectiveBundle d k proj J)
    (hL : InvariantTangentLine k f L)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm)
    (h : RayAction k F f J) (he : Ergodic f μ) (hF : Measurable F) :
    Ergodic F (μ.map (graph J hL)) := by
  have hm : MeasurePreserving (graph J hL) μ (μ.map (graph J hL)) :=
    ⟨(P.graph_continuous hL).measurable, rfl⟩
  exact hm.ergodic_of_ergodic_semiconj he hF (P.graph_semiconj hL hf hi h)

end ProjectiveBundle

namespace ProjectiveBundle

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [MetricSpace N] [ChartedSpace E(5) N]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {μ : Measure M} [IsProbabilityMeasure μ] {α a : ℝ}

theorem centerRay (P : ProjectiveBundle 5 3 proj J)
    (f : C1PlusHolderDiffeo I(3) M α) (hC : InvariantTangentLine 3 f C) (he : Ergodic f μ) :
    ∀ᵐ x ∂μ, CenterRay f.toHomeomorph.toEquiv J (graph (f := f.toHomeomorph.toEquiv) J hC)
      (lineExponent 3 μ f C) x := by
  filter_upwards [hC.ae_pure_rate f he] with x hx
  obtain ⟨v, hv, hn⟩ := hC.nontrivial x
  exact ⟨v, hn, (P.graph_eq (f := f.toHomeomorph.toEquiv) hC hv hn).symm, hx _ hv hn⟩

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) 1 N]
    [RiemannianBundle TX(5,N)] [IsContinuousRiemannianBundle E(5) TX(5,N)] {T : N ≃ᵐ N}

/-- The full vertical conclusion from the base spectrum and the geometry of
the projective bundle. No assumption on the slow line or the graph measure. -/
theorem center_vertical (P : ProjectiveBundle 5 3 proj J)
    (f : C1PlusHolderDiffeo I(3) M α) (hC : InvariantTangentLine 3 f C) (he : Ergodic f μ)
    (hT : ContMDiff I(5) I(5) 1 T) (hTi : ContMDiff I(5) I(5) 1 T.symm)
    (hp : ContMDiff I(5) I(3) 1 proj) (h : RayAction 3 T.toEquiv f.toHomeomorph.toEquiv J)
    (hc : 0 < lineExponent 3 μ f C) (ha : lineExponent 3 μ f C < a)
    (hb : RatesRealized 3 μ f (centerBaseRates a (lineExponent 3 μ f C))) :
    ∀ᵐ x ∂μ, CenterVertical T.toEquiv proj (graph (f := f.toHomeomorph.toEquiv) J hC x)
      a (lineExponent 3 μ f C) := by
  let F := f.toHomeomorph.toMeasurableEquiv
  let G := graph (f := F.toEquiv) J hC
  have hm : MeasurePreserving G μ (μ.map G) :=
    ⟨(P.graph_continuous (f := F.toEquiv) hC).measurable, rfl⟩
  let : IsProbabilityMeasure (μ.map G) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  have heT : Ergodic T (μ.map G) :=
    P.graph_ergodic hC f.holder.1 f.holder_symm.1 h he T.measurable
  have hFi : Ergodic F.symm μ := Ergodic.symm (e := F) he
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨_, hK, hk⟩ := P.smooth.unitBound P.toRayProjection.radial μ
  exact P.toRayProjection.center_of_returns (f := F) (F := T) h he heT hm
    f.holder.1 f.holder_symm.1 hT hTi hp (.of_forall fun _ => P.surjective hp _) hc ha hb
    (P.centerRay f hC he) (ae_boundedReturns he.toMeasurePreserving hK hk)
    (ae_boundedReturns hFi.toMeasurePreserving hK hk)

end ProjectiveBundle
end
end LedrappierYoung.Vertical
