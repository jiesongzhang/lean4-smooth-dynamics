import TheoremBBridge.VerticalQuotient

/-!
# Tangent direction from a curve contained in an immersed surface

Taking the inverse parameter on a small neighborhood first gives
continuity. Injectivity of the derivative then gives differentiability,
so every contained velocity belongs to its image.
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

namespace Surface

variable {B : ℝ × ℝ → M} {g : ℝ → ℝ × ℝ}

omit [RiemannianBundle TX(3,M)] in
set_option maxHeartbeats 950000 in
theorem parameter (hc : ContinuousAt g 0)
    (hd : MDifferentiableAt A I(3) B (g 0))
    (hi : Function.Injective (mfderiv A I(3) B (g 0)))
    (hh : MDifferentiableAt 𝓘(ℝ,ℝ) I(3) (B ∘ g) 0) :
    DifferentiableAt ℝ g 0 := by
  let y := B (g 0)
  let κ := extChartAt I(3) y
  have hy := mem_chart_source E(3) y
  have hκ : MDifferentiableAt I(3) I(3) κ y := mdifferentiableAt_extChartAt hy
  have ha := mdifferentiableAt_iff_differentiableAt.mp (hκ.comp (g 0) hd)
  have hb := mdifferentiableAt_iff_differentiableAt.mp (hκ.comp (f := B ∘ g) 0 hh)
  let T := fderiv ℝ (κ ∘ B) (g 0)
  have ht : Function.Injective T.toLinearMap := by
    let e := trivializationAt E(3) (TangentSpace I(3)) y
    have h := mfderiv_comp (g 0) hκ hd
    rw [mfderiv_eq_fderiv, show κ = extChartAt I(3) y from rfl,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hy] at h
    intro a b he
    have huv : e.continuousLinearMapAt ℝ y (mfderiv A I(3) B (g 0) a) =
        e.continuousLinearMapAt ℝ y (mfderiv A I(3) B (g 0) b) :=
      (DFunLike.congr_fun h a).symm.trans (he.trans (DFunLike.congr_fun h b))
    have huv' := congrArg (e.symmL ℝ y) huv
    rw [e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' y),
      e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' y)] at huv'
    exact hi huv'
  obtain ⟨L,hL⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ht)
  exact (ha.hasFDerivAt.of_comp_of_leftInverse hc hb.hasFDerivAt (.refl _ _)
    (f'symm := L.toContinuousLinearMap) (fun w => DFunLike.congr_fun hL w)).differentiableAt

variable [IsContinuousRiemannianBundle E(3) TX(3,M)] [IsRiemannianManifold I(3) M]

open DiskContraction

set_option maxHeartbeats 1400000 in
theorem velocity_mem (Q : SmoothFrame 3 M V)
    (hs : ContMDiffAt A I(3) 1 B 0) (hi : Function.Injective (mfderiv A I(3) B 0))
    {δ : ℝ → M} (hδ : MDifferentiableAt 𝓘(ℝ,ℝ) I(3) δ 0)
    (h : ∀ S ∈ 𝓝 (0:D), ∀ᶠ t in 𝓝 (0:ℝ), δ t ∈ B '' S) :
    ∃ v, vel Q δ 0 = (Q.q (B 0)).symm (derivative B 0 v) := by
  obtain ⟨K,S,hS,hK⟩ := chart_inverse_bound hs hi
  let η := Function.invFunOn B S ∘ δ
  have he : B ∘ η =ᶠ[𝓝 0] δ :=
    (h S hS).mono (fun _ hm => Function.invFunOn_eq hm)
  have ht : Tendsto η (𝓝 0) (𝓝 0) := by
    intro T hT
    change ∀ᶠ t in 𝓝 (0:ℝ), η t ∈ T
    filter_upwards [h _ (inter_mem hS hT),h S hS] with t ht hs'
    obtain ⟨q,⟨hq,hq'⟩,he'⟩ := ht
    have hd := hK q hq _ (Function.invFunOn_mem hs')
    rw [Function.invFunOn_eq hs',he',dist_self,mul_zero] at hd
    change η t ∈ T
    exact (show q = η t from dist_le_zero.mp hd) ▸ hq'
  have h0 : η 0 = 0 := tendsto_nhds_unique (tendsto_pure_nhds η 0) (ht.mono_left (pure_le_nhds _))
  have hc : ContinuousAt η 0 := by rw [ContinuousAt,h0]; exact ht
  have hη := parameter (B := B) hc
    (by rw [h0]; exact hs.mdifferentiableAt one_ne_zero)
    (by rw [h0]; exact hi) (hδ.congr_of_eventuallyEq he)
  exact ⟨_,(vel_congr he.symm).trans (vel_disk hs hη.hasDerivAt h0).symm⟩

end Surface

section

variable [AddCommGroup M] (P : FlatQuotient Q)

namespace FlatQuotient

open DiskContraction

theorem local_velocity {δ : ℝ → V} {s : ℝ} (hd : DifferentiableAt ℝ δ s) :
    vel Q (P.proj ∘ δ) s = deriv δ s := by
  have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ,V) δ s ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
      s).symm 1) = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (δ s)).symm (deriv δ s) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ δ s 1 = deriv δ s
    rw [fderiv_apply_one_eq_deriv]
  rw [vel, velocity, mfderiv_comp s (P.regular.mdifferentiable one_ne_zero _)
    hd.mdifferentiableAt, ContinuousLinearMap.comp_apply, he]
  change (Q.q (P.proj (δ s))).symm (mfderiv 𝓘(ℝ,V) I(3) P.proj (δ s) (deriv δ s)) = _
  erw [P.differential, LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem proj_derivative (hg : ContDiffAt ℝ 1 G 0) (w : ℝ × ℝ) :
    derivative (P.proj ∘ G) 0 w = Q.q (P.proj (G 0)) (fderiv ℝ G 0 w) := by
  have hd := (hg.differentiableAt one_ne_zero).mdifferentiableAt
  rw [derivative, mfderiv_comp _ (P.regular.mdifferentiable one_ne_zero _) hd,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
  exact P.differential _ _

theorem proj_immersion (hg : ContDiffAt ℝ 1 G 0) (hi : Function.Injective (fderiv ℝ G 0)) :
    Function.Injective (mfderiv A I(3) (P.proj ∘ G) 0) := by
  intro a b he
  have hh (w : D) : derivative (P.proj ∘ G) 0 w =
      Q.q (P.proj (G 0)) (fderiv ℝ G 0 w) := P.proj_derivative hg w
  exact hi ((Q.q _).injective ((hh a).symm.trans (he.trans (hh b))))

variable [IsContinuousRiemannianBundle E(3) TX(3,M)] [IsRiemannianManifold I(3) M]

theorem curve_direction (hg : ContDiffAt ℝ 1 G 0) (hi : Function.Injective (fderiv ℝ G 0))
    {δ : ℝ → M} (hδ : MDifferentiableAt 𝓘(ℝ,ℝ) I(3) δ 0)
    (h : ∀ S ∈ 𝓝 (0:D), ∀ᶠ t in 𝓝 (0:ℝ), δ t ∈ (P.proj ∘ G) '' S) :
    vel Q δ 0 ∈ Set.range (fderiv ℝ G 0) := by
  have hs : ContMDiffAt A I(3) 1 (P.proj ∘ G) 0 :=
    (P.regular (G 0)).comp _ (contMDiffAt_iff_contDiffAt.mpr hg)
  obtain ⟨w,hw⟩ := Surface.velocity_mem Q hs (P.proj_immersion hg hi) hδ h
  rw [P.proj_derivative hg,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] at hw
  exact ⟨w,hw.symm⟩

end FlatQuotient
end

open DiskContraction

/-- A local surface containing both germ families. -/
structure Immersed (Q : SmoothFrame 3 M V)
    (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (proj : V → M) (arc : M → ℝ → M) (G : (ℝ × ℝ) → V) : Prop where
  smooth : ContDiffAt ℝ 1 G 0
  immersion : Function.Injective (fderiv ℝ G 0)
  strong : StrongSaturated arc (proj ∘ G)
  center : ∃ γ, CenterPlaques Q C proj G γ

private theorem line_mem {x : M} {w a : V}
    (hC : InvariantTangentLine 3 f C)
    (ha : Q.q x a ∈ C x) (hn : a ≠ 0) (hr : a ∈ Set.range (fderiv ℝ G 0))
    (hw : Q.q x w ∈ C x) : w ∈ Set.range (fderiv ℝ G 0) := by
  rw [hC.span ha ((Q.q _).map_ne_zero_iff.mpr hn)] at hw
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hw
  rw [← map_smul] at hc
  obtain ⟨p,hp⟩ := hr
  exact ⟨c • p, by rw [map_smul,hp]; exact (Q.q _).injective hc⟩

variable [AddCommGroup M] {P : FlatQuotient Q}
    [IsContinuousRiemannianBundle E(3) TX(3,M)] [IsRiemannianManifold I(3) M]

set_option maxHeartbeats 1400000 in
theorem Immersed.sheet (h : Immersed Q C P.proj arc G)
    (hC : InvariantTangentLine 3 f C) (hU : InvariantTangentLine 3 f U)
    (S : StrongArcs 3 f arc U) : Sheet Q C U P.proj arc G := by
  refine ⟨h.smooth,?_,h.strong,h.center⟩
  have ht : Tendsto (fun s : ℝ => ((0 : D),s)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  rintro w (hw | hw)
  · obtain ⟨δ,hδ⟩ := h.center
    have hd : ContDiffAt ℝ 2 (δ 0) 0 := hδ.smooth.self_of_nhds
    have ha := hd.differentiableAt (by decide)
    have hf := (P.regular.mdifferentiable one_ne_zero _).comp 0 ha.mdifferentiableAt
    have hr := P.curve_direction h.smooth h.immersion hf (by
      intro T hT
      filter_upwards [ht.eventually (hδ.contained T hT)] with s hs
      obtain ⟨p,hp,hp'⟩ := hs
      exact ⟨p,hp,congrArg P.proj hp'⟩)
    rw [P.local_velocity ha] at hr
    have hm : Q.q (P.proj (δ 0 0)) (deriv (δ 0) 0) ∈ C (P.proj (δ 0 0)) :=
      hδ.tangent.self_of_nhds
    rw [hδ.start.self_of_nhds] at hm
    exact line_mem (f := f) hC hm hδ.regular hr hw
  · let x := P.proj (G 0)
    have ha := (S.smooth x 0 (by simpa using S.hr.le)).mdifferentiableAt one_ne_zero
    have hr := P.curve_direction h.smooth h.immersion ha
      (fun T hT => ht.eventually (h.strong T hT))
    obtain ⟨hm,hn⟩ := vel_origin Q S x
    exact line_mem (f := f) hU hm (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) hr hw

end
end LedrappierYoung.Vertical
