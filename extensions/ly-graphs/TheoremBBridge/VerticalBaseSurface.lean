import TheoremBBridge.VerticalTangency

/-!
# Local sections of a flat quotient

A lifted curve has velocity given by the inverse frame. Thus C¹
regularity of the velocity in the frame implies C² regularity upstairs,
even though the given quotient data require only a C¹ projection.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}
    {U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {arc : M → ℝ → M}

local notation "A" => 𝓘(ℝ, ℝ × ℝ)

variable {u : V →L[ℝ] ℝ} {G : ℝ × ℝ → V} {proj : V → M}
    {γ : ℝ × ℝ → ℝ → V}

local notation "D" => ℝ × ℝ
local notation "Y" => (ℝ × ℝ) × ℝ

open DiskContraction

local notation "R" => 𝓘(ℝ,ℝ)

set_option maxHeartbeats 700000 in
theorem velocity_smooth (Q : SmoothFrame 3 M V) {δ : ℝ → M} {s : ℝ}
    (hd : ContMDiffAt R I(3) 2 δ s) : ContDiffAt ℝ 1 (vel Q δ) s := by
  let e : ℝ → TangentBundle R ℝ := fun a => ⟨a,(NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm 1⟩
  have he : ContMDiff R (R).tangent 1 e := by
    let c : ℝ → ModelProd ℝ ℝ := fun a => (a,1)
    have h : ContMDiff R (R).tangent 1 c := by
      intro a
      refine contMDiffAt_iff.mpr ⟨continuousAt_id.prodMk continuousAt_const,?_⟩
      exact (contDiffAt_id.prodMk contDiffAt_const).contDiffWithinAt
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h
  have h₁ := hd.contMDiffAt_tangentMap (X := e s) (m := 1) (by decide)
  exact contMDiffAt_iff_contDiffAt.mp
    ((Q.inverse_smooth _).comp s (h₁.comp s (he _)))

private theorem curve_smooth {δ v : ℝ → V} {s : ℝ}
    (h : ∀ᶠ t in 𝓝 s, HasDerivAt δ (v t) t) (hv : ContDiffAt ℝ 1 v s) :
    ContDiffAt ℝ 2 δ s := by
  obtain ⟨S,hS,ho,hs⟩ := mem_nhds_iff.mp (h.and (hv.eventually (by simp)))
  suffices hh : ContDiffOn ℝ (1+1) δ S from hh.contDiffAt (ho.mem_nhds hs)
  refine (contDiffOn_succ_iff_deriv_of_isOpen ho).mpr ⟨?_,by simp,?_⟩
  · exact fun x hx => (hS hx).1.differentiableAt.differentiableWithinAt
  · have hu : ContDiffOn ℝ 1 v S := fun x hx =>
      (show ContDiffAt ℝ 1 v x from (hS hx).2).contDiffWithinAt
    exact hu.congr fun x hx => (hS hx).1.deriv

variable [AddCommGroup M] (P : FlatQuotient Q)

namespace FlatQuotient

variable [CompactSpace M] [ConnectedSpace M]

theorem smooth_section_at (x : M) :
    ∃ σ : M → V, ∀ᶠ y in 𝓝 x, ContMDiffAt I(3) 𝓘(ℝ,V) 1 σ y ∧ P.proj (σ y) = y := by
  obtain ⟨p,rfl⟩ := P.surjective x
  let d : M → M := fun y => y - P.proj p
  have hd : ContMDiff I(3) I(3) 1 d :=
    P.difference.comp (contMDiff_id.prodMk contMDiff_const)
  have hs : d (P.proj p) ∈ P.at_zero.localInverse.source := by
    simpa [d] using P.at_zero.localInverse_mem_source
  have he := P.at_zero.localInverse_open_source.mem_nhds hs
  refine ⟨fun y => P.at_zero.localInverse (d y) + p,?_⟩
  filter_upwards [hd.continuous.continuousAt.preimage_mem_nhds he] with y hy
  have hy' : d y ∈ P.at_zero.localInverse.source := hy
  refine ⟨((P.at_zero.contMDiffOn_localInverse.contMDiffAt
    (P.at_zero.localInverse_open_source.mem_nhds hy')).comp _ (hd _)).add contMDiffAt_const,?_⟩
  rw [map_add,P.at_zero.localInverse_right_inv hy']
  exact sub_add_cancel _ _

end FlatQuotient

variable {φ : (ℝ × ℝ) → M} {δ : (ℝ × ℝ) → ℝ → M}

/-- Center curves in the base manifold. Velocities and their first
derivatives are expressed in the given smooth frame. -/
structure BaseCenterPlaques (Q : SmoothFrame 3 M V)
    (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (φ : (ℝ × ℝ) → M) (δ : (ℝ × ℝ) → ℝ → M) : Prop where
  start : ∀ᶠ p in 𝓝 (0 : D), δ p 0 = φ p
  regular : vel Q (δ 0) 0 ≠ 0
  continuous : ContinuousAt (fun q : Y => δ q.1 q.2) 0
  first : ContinuousAt (fun q : Y => vel Q (δ q.1) q.2) 0
  second : ContinuousAt (fun q : Y => deriv (vel Q (δ q.1)) q.2) 0
  smooth : ∀ᶠ q in 𝓝 (0 : Y), ContMDiffAt R I(3) 2 (δ q.1) q.2
  tangent : ∀ᶠ q in 𝓝 (0 : Y), velocity 3 (δ q.1) q.2 ∈ C (δ q.1 q.2)
  contained : ∀ S ∈ 𝓝 (0 : D), ∀ᶠ q in 𝓝 (0 : Y), δ q.1 q.2 ∈ φ '' S

namespace BaseCenterPlaques

variable (h : BaseCenterPlaques Q C φ δ) (P : FlatQuotient Q) {σ : M → V}
    (hs : ∀ᶠ y in 𝓝 (φ 0), ContMDiffAt I(3) 𝓘(ℝ,V) 1 σ y ∧ P.proj (σ y) = y)

include h hs in
set_option maxHeartbeats 1500000 in
theorem lift : CenterPlaques Q C P.proj (σ ∘ φ) (fun p => σ ∘ δ p) := by
  have h0 : δ 0 0 = φ 0 := h.start.self_of_nhds
  have hq : Tendsto (fun q : Y => δ q.1 q.2) (𝓝 0) (𝓝 (φ 0)) := by
    rw [← h0]
    exact h.continuous.tendsto
  have he := hq.eventually hs
  have h₁ : ∀ᶠ q in 𝓝 (0:Y), HasDerivAt (σ ∘ δ q.1) (vel Q (δ q.1) q.2) q.2 := by
    filter_upwards [h.smooth,he.eventually_nhds] with q hd' hh
    have hd := hd'.mdifferentiableAt (by decide)
    have hu := mdifferentiableAt_iff_differentiableAt.mp
      ((hh.self_of_nhds.1.mdifferentiableAt one_ne_zero).comp _ hd)
    have heq : P.proj ∘ (σ ∘ δ q.1) =ᶠ[𝓝 q.2] δ q.1 := by
      have ht : Tendsto (fun a : ℝ => (q.1,a)) (𝓝 q.2) (𝓝 q) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      exact (ht.eventually hh).mono (fun a ha => ha.2)
    rw [← vel_congr heq, P.local_velocity hu]
    exact hu.hasDerivAt
  have h₂ : ∀ᶠ q in 𝓝 (0:Y),
      (∀ᶠ a in 𝓝 q.2, HasDerivAt (σ ∘ δ q.1) (vel Q (δ q.1) a) a) := by
    filter_upwards [h₁.eventually_nhds] with q hq'
    have ht : Tendsto (fun a : ℝ => (q.1,a)) (𝓝 q.2) (𝓝 q) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact ht.eventually hq'
  refine ⟨h.start.mono (fun _ ha => congrArg σ ha),?_,?_,?_,?_,?_,?_,?_⟩
  · exact h₁.self_of_nhds.deriv.trans_ne h.regular
  · exact hs.self_of_nhds.1.continuousAt.comp_of_eq h.continuous h0
  · exact h.first.congr_of_eventuallyEq (h₁.mono fun _ ha => ha.deriv)
  · refine h.second.congr_of_eventuallyEq ?_
    filter_upwards [h₂] with q hh
    exact (show deriv (σ ∘ δ q.1) =ᶠ[𝓝 q.2] vel Q (δ q.1) from
      hh.mono (fun _ ha => ha.deriv)).deriv_eq
  · filter_upwards [h₂,h.smooth] with q hq' hsm using curve_smooth hq' (velocity_smooth Q hsm)
  · filter_upwards [he,h₁,h.tangent] with q he' hd hm
    change Q.q (P.proj (σ (δ q.1 q.2))) (deriv (σ ∘ δ q.1) q.2) ∈ C _
    rw [he'.2,hd.deriv,vel,LinearIsometryEquiv.apply_symm_apply]
    exact hm
  · intro S hS
    filter_upwards [h.contained S hS] with q hq'
    obtain ⟨p,hp,hp'⟩ := hq'
    exact ⟨p,hp,congrArg σ hp'⟩

end BaseCenterPlaques

section

variable [MeasurableSpace M] {μ : Measure M}

/-- The only local surfaces supplied are immersions into the base M. -/
def HasBaseSurfaces (μ : Measure M) (Q : SmoothFrame 3 M V)
    (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)) (arc : M → ℝ → M) : Prop :=
  ∃ᶠ x in ae μ, ∃ φ : ℝ × ℝ → M, φ 0 = x ∧ ContMDiffAt A I(3) 1 φ 0 ∧
    Function.Injective (mfderiv A I(3) φ 0) ∧ StrongSaturated arc φ ∧
    ∃ δ, BaseCenterPlaques Q C φ δ

omit [MeasurableSpace M] in
theorem FlatQuotient.injective_lift {φ : ℝ × ℝ → M}
    (hi : Function.Injective (mfderiv A I(3) φ 0))
    (hG : ContDiffAt ℝ 1 G 0) (he : P.proj ∘ G =ᶠ[𝓝 0] φ) :
    Function.Injective (fderiv ℝ G 0) := by
  have hd := (hG.differentiableAt one_ne_zero).mdifferentiableAt
  rw [he.symm.mfderiv_eq, mfderiv_comp _ (P.regular.mdifferentiable one_ne_zero _) hd,
    mfderiv_eq_fderiv] at hi
  intro a b ha
  apply hi
  exact congrArg (fun w : V => tangentSpaceCast I(3) ((P.proj ∘ G) 0) (φ 0)
    (mfderiv 𝓘(ℝ,V) I(3) P.proj (G 0) w)) ha

variable [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)] [IsRiemannianManifold I(3) M]

set_option maxHeartbeats 1500000 in
theorem HasBaseSurfaces.sheets (h : HasBaseSurfaces μ Q C arc)
    (hC : InvariantTangentLine 3 f C) (hU : InvariantTangentLine 3 f U)
    (S : StrongArcs 3 f arc U) :
    HasSheets μ Q C U P.proj arc := by
  obtain ⟨g,hg,hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) TX(3,M) := ⟨g,hg.continuous,hg'⟩
  unfold HasBaseSurfaces at h
  refine h.mono ?_
  rintro x ⟨φ,hx,hs,hi,ha,δ,hδ⟩
  obtain ⟨σ,hσ⟩ := P.smooth_section_at (φ 0)
  have hG := contMDiffAt_iff_contDiffAt.mp (hσ.self_of_nhds.1.comp 0 hs)
  have he : P.proj ∘ (σ ∘ φ) =ᶠ[𝓝 0] φ :=
    (hs.continuousAt.eventually hσ).mono (fun _ hv => hv.2)
  refine ⟨σ ∘ φ,he.eq_of_nhds.trans hx,?_⟩
  have hh : Immersed Q C P.proj arc (σ ∘ φ) :=
    ⟨hG,P.injective_lift hi hG he,ha.congr he,_,hδ.lift P hσ⟩
  exact hh.sheet (P := P) hC hU S

end

end
end LedrappierYoung.Vertical
