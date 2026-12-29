import TheoremBBridge.VerticalRegular

/-!
# Lifting strong arcs inside a graph

Only set-theoretic inclusion of small arcs in the local graph is used.
The graph is an immersion by its two linear coordinates. Its local
inverse is Lipschitz, giving continuous lifts and hence differentiable
lifts through the covering projection.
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




open Metric

/-- Saturation as a condition on germs. No arc parameters on the disk are given. -/
def StrongSaturated (arc : M → ℝ → M) (B : ℝ × ℝ → M) : Prop :=
  ∀ S ∈ 𝓝 (0 : ℝ × ℝ), ∀ᶠ q in 𝓝 (0 : (ℝ × ℝ) × ℝ), arc (B q.1) q.2 ∈ B '' S

namespace FlatLift

omit [ChartedSpace E(3) M] [RiemannianBundle TX(3,M)] [IsManifold I(3) ∞ M] in
private theorem continuous_lift {δ : ℝ → M} {B : ℝ × ℝ → M} {S : Set (ℝ × ℝ)}
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ K * dist (B p) (B q))
    {s : ℝ} (hd : ContinuousAt δ s) (h : ∀ᶠ t in 𝓝 s, δ t ∈ B '' S) :
    ContinuousAt (Function.invFunOn B S ∘ δ) s := by
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hm := h.self_of_nhds
  filter_upwards [h,hd.eventually (ball_mem_nhds _ (show 0 < ε/(K+1) by positivity))] with t ht ht'
  have hh := hb _ (Function.invFunOn_mem ht) _ (Function.invFunOn_mem hm)
  rw [Function.invFunOn_eq ht, Function.invFunOn_eq hm] at hh
  have he := (lt_div_iff₀ (show 0 < K+1 by positivity)).mp (mem_ball.mp ht')
  exact hh.trans_lt (by nlinarith [dist_nonneg (x := δ t) (y := δ s)])

variable [IsContinuousRiemannianBundle E(3) TX(3,M)] [IsRiemannianManifold I(3) M]
    (L : FlatLift Q f z) {G : ℝ × ℝ → V} {u : V →L[ℝ] ℝ}

set_option maxHeartbeats 1700000 in
theorem lift_arc (D : StrongArcs 3 f arc U) (hg : ContDiffAt ℝ 1 G 0)
    (h : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), (z (G p - G 0),u (G p - G 0)) = p)
    (hs : StrongSaturated arc (L.proj ∘ G)) :
    ∃ r > (0 : ℝ), r ≤ D.r ∧ ∀ p ∈ square r, ∃ γ : ℝ → V, γ 0 = G p ∧
      ∀ s ∈ Ioo (-r) r, DifferentiableAt ℝ γ s ∧ L.proj (γ s) = arc (L.proj (G p)) s ∧
        G (z (γ s - G 0),u (γ s - G 0)) = γ s := by
  let B := L.proj ∘ G
  obtain ⟨K,T,hT,hK⟩ := chart_inverse_bound (L.graph_smooth hg) (L.graph_injective hg h)
  let S := T ∩ {q | ContDiffAt ℝ 1 G q} ∩ {q | (z (G q - G 0), u (G q - G 0)) = q}
  have hS : S ∈ 𝓝 0 := inter_mem (inter_mem hT (hg.eventually (by simp))) h
  have hb (p : ℝ × ℝ) (hp : p ∈ S) (q : ℝ × ℝ) (hq : q ∈ S) :
      dist p q ≤ (K : ℝ) * dist (B p) (B q) := hK _ hp.1.1 _ hq.1.1
  have hnear : ∀ᶠ q in 𝓝 (0 : (ℝ × ℝ) × ℝ), q.1 ∈ S ∧ arc (B q.1) q.2 ∈ B '' S :=
    (show ∀ᶠ q in 𝓝 (0 : (ℝ × ℝ) × ℝ), q.1 ∈ S from continuous_fst.continuousAt hS).and (hs S hS)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR D.hr)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hr'
  refine ⟨r,hr,h2.le,?_⟩
  rintro p ⟨hp,hq⟩
  have hinner (s : ℝ) (hs : s ∈ Ioo (-r) r) : p ∈ S ∧ arc (B p) s ∈ B '' S := by
    refine hsub (show (p,s) ∈ ball (0 : (ℝ × ℝ) × ℝ) R from ?_)
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    change max (max (dist p.1 0) (dist p.2 0)) (dist s 0) < R
    simp only [Real.dist_eq,sub_zero]
    exact (max_le (max_le (abs_le.mpr hp) (abs_le.mpr hq))
      (abs_le.mpr (Ioo_subset_Icc_self hs))).trans_lt h1
  let g := Function.invFunOn B S ∘ arc (B p)
  have hm (s : ℝ) (hs : s ∈ Ioo (-r) r) : g s ∈ S ∧ B (g s) = arc (B p) s :=
    ⟨Function.invFunOn_mem (hinner s hs).2,Function.invFunOn_eq (hinner s hs).2⟩
  refine ⟨G ∘ g,?_,?_⟩
  · have hz : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr,hr⟩
    have he := hb _ (hm _ hz).1 p (hinner _ hz).1
    rw [(hm _ hz).2, D.origin, dist_self,mul_zero] at he
    exact congrArg G (dist_le_zero.mp he)
  intro s hs'
  have hd := D.smooth (B p) s ((abs_lt.mpr hs').le.trans h2.le)
  have hc : ContinuousAt g s := continuous_lift K.coe_nonneg hb hd.continuousAt
    ((isOpen_Ioo.eventually_mem hs').mono fun a ha => (hinner a ha).2)
  have he : L.proj ∘ (G ∘ g) =ᶠ[𝓝 s] arc (B p) :=
    (isOpen_Ioo.eventually_mem hs').mono fun a ha => (hm a ha).2
  refine ⟨L.lift_differentiable ((show ContDiffAt ℝ 1 G (g s) from (hm s hs').1.1.2).continuousAt.comp hc)
    ((hd.mdifferentiableAt one_ne_zero).congr_of_eventuallyEq he),(hm s hs').2,?_⟩
  exact congrArg G (hm s hs').1.2

end FlatLift
end
end LedrappierYoung.Vertical
