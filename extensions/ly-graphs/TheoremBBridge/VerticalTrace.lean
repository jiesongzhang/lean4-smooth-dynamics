import TheoremBBridge.VerticalStrong

/-!
# Center traces give the center derivative

The unit derivative of height and the cone bound control the true
velocity of each lifted center curve. Together the two traces give
the uniform differential estimates on a neighborhood of the origin.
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

namespace DiskContraction


variable [FiniteDimensional ℝ V] [MeasurableSpace M] [CompactSpace M] [BorelSpace M]
    {B : ℝ × ℝ → M} {ρ H t y : ℝ} {base : V} {u : V →L[ℝ] ℝ}
    {L : FlatLift Q f z} {hz : Transverse Q C z} {h : InvariantTangentLine 3 f C}

set_option maxHeartbeats 1300000 in
theorem center_derivative (S : CenterTrace (L.centerLift hz h) u base B ρ H t y)
    (hs : ContMDiffAt A I(3) 1 B (t,y)) (ht : t ∈ Ioo (-2*ρ) (2*ρ)) :
    let a := (L.centerLift hz h).slope u (B (t,y))
    derivative B (t,y) (1,a) ∈ C (B (t,y)) ∧ derivative B (t,y) (1,a) ≠ 0 ∧
      ‖derivative B (t,y) (1,a)‖ ≤ (L.centerLift hz h).K := by
  intro a
  let P := L.centerLift hz h
  have hd := (S.smooth.differentiable (by decide)) t
  have hz' : P.z (deriv S.γ t) = 1 := by
    have hh := P.z.hasFDerivAt.comp_hasDerivAt t (hd.hasDerivAt.sub_const base)
    have he : (⇑P.z ∘ (fun r => S.γ r - base)) =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using S.height r hr
    exact (hh.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id _)
  let γ (s : ℝ) := (s,S.ordinate s)
  have hp : γ t = (t,y) := Prod.ext rfl S.start
  have hγ : HasDerivAt γ (1,a) t := by
    have ha := S.hasDeriv ht
    rw [show S.ordinate t = y from S.start] at ha
    exact (hasDerivAt_id _).prodMk ha
  have he : B ∘ γ =ᶠ[𝓝 t] L.proj ∘ S.γ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (S.projected _ hs).symm
  have hv := (vel_disk (Q := Q) hs hγ hp).trans ((vel_congr he).trans (vel_proj L hd))
  obtain ⟨b,hb,hb'⟩ := S.tangent _ ht
  have hh : P.proj (S.γ t) = B (t,y) := (S.projected _ ht).trans (congrArg B hp)
  change deriv S.γ t = b • P.e (P.proj (S.γ t)) at hb'
  rw [hh] at hb'
  rw [hb',map_smul,smul_eq_mul] at hz'
  rw [hb'] at hv
  have he' := (Q.q (B (t,y))).symm_apply_eq.mp hv
  rw [he']
  refine ⟨?_,?_,?_⟩
  · rw [map_smul]
    exact (C _).smul_mem _ (hz.unit_spec h _).2.1
  · rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map,norm_smul,P.inv.unit,mul_one]
    exact norm_ne_zero_iff.mpr hb
  · rw [LinearIsometryEquiv.norm_map,norm_smul,P.inv.unit,mul_one,Real.norm_eq_abs]
    apply (le_mul_of_one_le_right (abs_nonneg _) (P.cone (B (t,y)))).trans_eq
    rw [mul_left_comm,← abs_mul,hz',abs_one,mul_one]

set_option maxHeartbeats 1100000 in
theorem adapted (D : StrongArcs 3 f arc U) (B : PlanarDisk (L.centerLift hz h) arc)
    (hs : ContMDiffAt A I(3) 1 B.chart 0) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), AdaptedAt B.chart C U (max (L.centerLift hz h).K B.H) p := by
  have hm : Ioo (-B.ρ) B.ρ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_of_pos B.pos) B.pos
  have hn : Ioo (-B.ρ) B.ρ ×ˢ Ioo (-B.ρ) B.ρ ∈ 𝓝 (0 : ℝ × ℝ) :=
    prod_mem_nhds hm hm
  filter_upwards [hn,eventually_smooth hs] with p hp hs'
  rcases p with ⟨t,y⟩
  change t ∈ Ioo (-B.ρ) B.ρ ∧ y ∈ Ioo (-B.ρ) B.ρ at hp
  have hh : (t,y) ∈ square B.ρ :=
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have ht : t ∈ Ioo (-2*B.ρ) (2*B.ρ) := by
    constructor <;> linarith [hp.1.1, hp.1.2, B.pos]
  have hc := center_derivative (B.center t y hh) hs' ht
  obtain ⟨b,hb,hu,hu',hu''⟩ := strong_derivative Q D (B.strong t y hh) hs' hp.2
  exact ⟨_,b,B.tilt _,hb,hc.1,hc.2.2.trans (le_max_left _ _),
    hu,hu'.trans_le (hu''.trans (le_max_right _ _))⟩

end DiskContraction
end
end LedrappierYoung.Vertical
