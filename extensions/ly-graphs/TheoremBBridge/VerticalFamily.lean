import TheoremBBridge.VerticalGraphs
import TheoremBBridge.VerticalReparam

/-!
# Center arcs as germs of regular curves

Curves may have arbitrary speed and either orientation. The curve
and its first two derivatives need be jointly continuous only at the
single chosen center. No differentiability in the transverse parameter
is assumed.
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


/-- Geometric data near a single center, before choosing a height parameter. -/
structure CenterFamily (Q : SmoothFrame 3 M V)
    (C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)) (proj : V → M)
    (z u : V →L[ℝ] ℝ) (G : (ℝ × ℝ) → V) (γ : (ℝ × ℝ) → ℝ → V) : Prop where
  start : ∀ᶠ p in 𝓝 (0 : D), γ p 0 = G p
  regular : deriv (γ 0) 0 ≠ 0
  continuous : ContinuousAt (fun q : Y => γ q.1 q.2) 0
  first : ContinuousAt (fun q : Y => deriv (γ q.1) q.2) 0
  second : ContinuousAt (fun q : Y => deriv (deriv (γ q.1)) q.2) 0
  smooth : ∀ᶠ q in 𝓝 (0 : Y), ContDiffAt ℝ 2 (γ q.1) q.2
  tangent : ∀ᶠ q in 𝓝 (0 : Y), Q.q (proj (γ q.1 q.2)) (deriv (γ q.1) q.2) ∈ C (proj (γ q.1 q.2))
  contained : ∀ᶠ q in 𝓝 (0 : Y),
    G (z (γ q.1 q.2 - G 0), u (γ q.1 q.2 - G 0)) = γ q.1 q.2

namespace CenterFamily

open HeightParameter

private theorem rectangle {S : Set (D)} {T : Set (Y)} {k : ℝ}
    (hk : 0 < k) (hS : S ∈ 𝓝 (0 : D)) (hT : T ∈ 𝓝 (0 : Y)) :
    ∃ R > (0:ℝ), ∃ r > (0:ℝ), 4*R < k*(r/2) ∧
      square R ⊆ S ∧ ∀ p ∈ square R, ∀ t ∈ Ioo (-r) r, (p,t) ∈ T := by
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨R,hR,hsmall⟩ := exists_between
    (lt_min ha (lt_min hr (show 0 < k*(r/2)/4 by positivity)))
  simp only [lt_min_iff] at hsmall
  have hd (p : D) (hp : p ∈ square R) : dist p 0 ≤ R := by
    rw [Prod.dist_eq]
    change max (dist p.1 0) (dist p.2 0) ≤ R
    rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
    exact max_le (abs_le.mpr hp.1) (abs_le.mpr hp.2)
  refine ⟨R,hR,r,hr,by linarith [hsmall.2.2],fun p hp =>
    hs (Metric.mem_ball.mpr ((hd p hp).trans_lt hsmall.1)),?_⟩
  intro p hp t ht'
  apply ht
  rw [Metric.mem_ball, Prod.dist_eq]
  change max (dist p 0) (dist t 0) < r
  rw [Real.dist_eq,sub_zero]
  exact max_lt ((hd p hp).trans_lt hsmall.2.1) (abs_lt.mpr ht')

variable (h : CenterFamily Q C proj z u G γ)

private theorem bounds {v w : (Y) → V}
    (hv : ContinuousAt v 0) (hw : ContinuousAt w 0) (hn : z (v 0) ≠ 0) :
    ∃ k > (0:ℝ), ∃ H : ℝ, ∀ᶠ q in 𝓝 (0 : Y),
      k ≤ |z (v q)| ∧ ‖acceleration z (v q) (w q)‖ ≤ H := by
  have h₁ : ContinuousAt (fun q => |z (v q)|) 0 :=
    (z.continuous.continuousAt.comp hv).abs
  have h₂ : ContinuousAt (fun q => ‖acceleration z (v q) (w q)‖) 0 :=
    ((continuous_acceleration (w := w 0) hn).comp (f := fun q => (v q,w q))
      (hv.prodMk_nhds hw)).norm
  refine ⟨_,half_pos (abs_pos.mpr hn), ‖acceleration z (v 0) (w 0)‖ + 1, ?_⟩
  exact (h₁.tendsto.eventually_const_le (half_lt_self (abs_pos.mpr hn))).and
    (h₂.tendsto.eventually_le_const (lt_add_one ‖acceleration z (v 0) (w 0)‖))

include h in
set_option maxHeartbeats 1500000 in
theorem curves (hz : Transverse Q C z)
    (hc : ∀ᶠ p in 𝓝 (0 : D), (z (G p - G 0), u (G p - G 0)) = p) :
    ∃ R > (0:ℝ), ∃ H : ℝ, CenterCurves Q C proj z u G R H := by
  obtain ⟨k,hk,H,hH⟩ := bounds h.first h.second (hz _ _ h.tangent.self_of_nhds h.regular)
  obtain ⟨R,hR,r,hr,hsmall,hs,ht⟩ :=
    rectangle hk (h.start.and hc) (hH.and (h.smooth.and (h.tangent.and h.contained)))
  refine ⟨R,hR,H,?_⟩
  intro p hp
  have hp' : γ p 0 = G p ∧ (z (G p - G 0), u (G p - G 0)) = p := hs hp
  have he : z (γ p 0 - G 0) = p.1 := by
    rw [hp'.1]
    exact congrArg Prod.fst hp'.2
  obtain ⟨δ,hδ,h0,hδ'⟩ := reparam hr hk hR hsmall hp.1 he
    (fun a ha => ⟨(ht p hp a ha).2.1,(ht p hp a ha).1.1⟩)
  refine ⟨δ,hδ,h0.trans hp'.1,?_⟩
  intro s hmem
  have hm : s ∈ Ioo (-(2*R)) (2*R) := by simpa only [neg_mul] using hmem
  obtain ⟨a,ha,hea,hz',hd,hdd⟩ := hδ' s hm
  have h₁ := ht p hp a ha
  refine ⟨hz',?_,?_,?_⟩
  · rw [hea] at hz' ⊢
    rw [← hz']
    exact h₁.2.2.2
  · rw [hea,hd,HeightParameter.velocity,map_smul]
    exact (C _).smul_mem _ h₁.2.2.1
  · rw [hdd]
    exact h₁.1.2

end CenterFamily
end
end LedrappierYoung.Vertical
