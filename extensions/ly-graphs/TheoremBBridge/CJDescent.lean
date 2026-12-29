import TheoremBBridge.CJSmooth
import TheoremBBridge.VerticalBaseSurface

/-!
# Descent of immersed surfaces and their center plaques

The covering projection is C² by the frame differential identity.
Consequently C² along each center curve descends with the same two
frame derivatives. This gives exactly the local surface hypothesis
in the base-manifold version of the perturbation theorem.
-/

open MeasureTheory Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff MeasureTheory

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open LedrappierYoung.StrongArc
open DiskContraction

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup M] {Q : SmoothFrame 3 M V}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {arc : M → ℝ → M} {G : ℝ × ℝ → V} {γ : ℝ × ℝ → ℝ → V}
    (P : FlatQuotient Q)

local notation "A" => 𝓘(ℝ,ℝ × ℝ)
local notation "Y" => (ℝ × ℝ) × ℝ

theorem FlatQuotient.regular_two : ContMDiff 𝓘(ℝ,V) I(3) 2 P.proj := by
  let e := trivializationAt E(3) TX(3,M) (0:M)
  let a := (e.continuousLinearEquivAt ℝ 0 (FiberBundle.mem_baseSet_trivializationAt' 0)).toLinearEquiv
  let : FiniteDimensional ℝ V := ((Q.q 0).toLinearEquiv.trans a).symm.finiteDimensional
  refine twice_of_columns P.regular fun w => ?_
  have h := (Q.section_smooth w).comp P.regular
  convert! h using 1
  funext x
  exact congrArg (fun v => (⟨P.proj x,v⟩ : TangentBundle I(3) M)) (P.differential x w)

set_option maxHeartbeats 900000 in
theorem CenterPlaques.descend (h : CenterPlaques Q C P.proj G γ) :
    BaseCenterPlaques Q C (P.proj ∘ G) (fun p => P.proj ∘ γ p) := by
  have h₁ : ∀ᶠ q in 𝓝 (0 : Y), vel Q (P.proj ∘ γ q.1) q.2 = deriv (γ q.1) q.2 :=
    h.smooth.mono fun _ hd => P.local_velocity (hd.differentiableAt (by decide))
  refine ⟨h.start.mono (fun _ ha => congrArg P.proj ha),
    h₁.self_of_nhds.trans_ne h.regular,
    P.regular.continuous.continuousAt.comp h.continuous,
    h.first.congr_of_eventuallyEq h₁,?_,?_,?_,?_⟩
  · refine h.second.congr_of_eventuallyEq ?_
    filter_upwards [h₁.eventually_nhds] with q hq
    have ht : Tendsto (fun a : ℝ => (q.1,a)) (𝓝 q.2) (𝓝 q) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (show vel Q (P.proj ∘ γ q.1) =ᶠ[𝓝 q.2] deriv (γ q.1) from
      ht.eventually hq).deriv_eq
  · filter_upwards [h.smooth] with q hq
    exact (P.regular_two _).comp q.2 (contMDiffAt_iff_contDiffAt.mpr hq)
  · filter_upwards [h.tangent,h₁] with q ht hv
    rw [← hv,vel] at ht
    erw [LinearIsometryEquiv.apply_symm_apply] at ht
    exact ht
  · intro S hS
    filter_upwards [h.contained S hS] with q hq
    obtain ⟨p,hp,hp'⟩ := hq
    exact ⟨p,hp,congrArg P.proj hp'⟩

theorem Immersed.base (h : Immersed Q C P.proj arc G) :
    ContMDiffAt A I(3) 1 (P.proj ∘ G) 0 ∧
    Function.Injective (mfderiv A I(3) (P.proj ∘ G) 0) ∧
    StrongSaturated arc (P.proj ∘ G) ∧
    ∃ δ, BaseCenterPlaques Q C (P.proj ∘ G) δ := by
  obtain ⟨γ,hγ⟩ := h.center
  exact ⟨(P.regular _).comp 0 (contMDiffAt_iff_contDiffAt.mpr h.smooth),
    P.proj_immersion h.smooth h.immersion,h.strong,_,hγ.descend P⟩

theorem HasBaseSurfaces.of_immersed [MeasurableSpace M] {μ : Measure M}
    (h : ∃ᶠ x in ae μ, ∃ G : ℝ × ℝ → V, P.proj (G 0) = x ∧ Immersed Q C P.proj arc G) :
    HasBaseSurfaces μ Q C arc := by
  unfold HasBaseSurfaces
  refine h.mono ?_
  rintro x ⟨G,hG,h⟩
  exact ⟨P.proj ∘ G,hG,h.base P⟩

end
end LedrappierYoung.Vertical
