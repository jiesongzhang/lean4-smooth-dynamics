module

public import Billiards.RestartAnalyticRay
public import Billiards.RestartAnalyticImplicit

/-!
# Analytic dependence of every fixed reflection

A regular analytic boundary is specified by local analytic defining
functions with outward unit differential at their base points and local
analytic extensions of the normal. An implicit solution near a transverse
hit has positive incoming scalar product. Two hits with this sign on the
same oriented line coincide, so this branch is the actual next impact.
No continuity of the selected impact times is assumed.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Optics Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {v : E}

def Regular (O : Oval E) : Prop :=
  ∀ q ∈ frontier O.body, ∃ (G : E → ℝ) (N : E → E),
    AnalyticAt ℝ G q ∧ AnalyticAt ℝ N q ∧
    HasFDerivAt G (innerSL ℝ (O.normal q)) q ∧
    ∀ᶠ p in 𝓝 q, (G p = 0 ↔ p ∈ frontier O.body) ∧
      (p ∈ frontier O.body → N p = O.normal p) ∧ (G p < 0 → p ∈ interior O.body)

theorem unique_outgoing_end {p u : E} {s t : ℝ}
    (a : p + s • u ∈ frontier O.body) (b : p + t • u ∈ frontier O.body)
    (ha : 0 < ⟪u,O.normal (p+s • u)⟫_ℝ) (hb : 0 < ⟪u,O.normal (p+t • u)⟫_ℝ) :
    s = t := by
  have h₁ := O.support _ a _ (O.boundary_inside b)
  have h₂ := O.support _ b _ (O.boundary_inside a)
  rw [add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_left] at h₁ h₂
  exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_left h₂ hb))
    (sub_nonpos.mp (nonpos_of_mul_nonpos_left h₁ ha))

theorem analytic_bounce {x : ℝ} {u n : ℝ → E}
    (hu : AnalyticAt ℝ u x) (hn : AnalyticAt ℝ n x) :
    AnalyticAt ℝ (fun y => bounce (u y) (n y)) x := by
  have h : AnalyticAt ℝ (fun y => ⟪u y,n y⟫_ℝ) x :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticAt_bilinear _).comp₂ hu hn
  have k : AnalyticAt ℝ (fun _ : ℝ => (2:ℝ)) x := analyticAt_const
  exact hu.sub ((k.mul h).smul hn)

namespace Rays

variable (B : Rays O v)

theorem analytic_step (reg : Regular O) {n : ℕ} {x : ℝ} (hx : x ∈ B.J)
    (hp : AnalyticAt ℝ (B.p n) x) (hv : AnalyticAt ℝ (B.u n) x) :
    AnalyticAt ℝ (B.d n) x ∧ AnalyticAt ℝ (B.p (n+1)) x ∧
      AnalyticAt ℝ (B.u (n+1)) x := by
  let t := B.d n x
  let q := B.p (n+1) x
  have hq : q ∈ frontier O.body := B.wall n x hx
  obtain ⟨G, N, hG, hN, der, chartLaw⟩ := reg q hq
  have eq : B.p n x + t • B.u n x = q := (B.step n x hx).symm
  have hzero : G q = 0 := chartLaw.self_of_nhds.1.mpr hq
  have hn : N q = O.normal q := chartLaw.self_of_nhds.2.1 hq
  let w : Pair → E := fun z => B.p n z.1 + z.2 • B.u n z.1
  have hw : AnalyticAt ℝ w (x,t) :=
    (hp.comp (f := Prod.fst) analyticAt_fst).add (analyticAt_snd.smul (hv.comp (f := Prod.fst) analyticAt_fst))
  have hgw : AnalyticAt ℝ (G ∘ w) (x,t) :=
    (show AnalyticAt ℝ G (w (x,t)) by
      change AnalyticAt ℝ G (B.p n x + t • B.u n x)
      rw [eq]
      exact hG).comp hw
  have hline : HasDerivAt (fun r : ℝ => B.p n x + r • B.u n x) (B.u n x) t := by
    simpa using ((hasDerivAt_id' t).smul_const (B.u n x)).const_add (B.p n x)
  have dr : HasFDerivAt G (innerSL ℝ (O.normal q)) (B.p n x + t • B.u n x) := by
    rw [eq]
    exact der
  have nz : deriv (fun r => (G ∘ w) (x,r)) t ≠ 0 := by
    have e := (dr.comp_hasDerivAt t hline).deriv
    change deriv (G ∘ (fun r : ℝ => B.p n x + r • B.u n x)) t ≠ 0
    rw [e]
    change ⟪O.normal q, B.u n x⟫_ℝ ≠ 0
    rw [real_inner_comm]
    exact (B.incoming n x hx).ne'
  obtain ⟨r, hr, hrx, hrG⟩ := implicit_root hgw (show G (w (x,t)) = 0 from
    (congrArg G eq).trans hzero) nz
  let a := fun y => B.p n y + r y • B.u n y
  have ha : AnalyticAt ℝ a x := hp.add (hr.smul hv)
  have hax : a x = q := by unfold a; rw [hrx, eq]
  have hNa : AnalyticAt ℝ (N ∘ a) x :=
    (show AnalyticAt ℝ N (a x) by rw [hax]; exact hN).comp ha
  have pos : 0 < ⟪B.u n x, N (a x)⟫_ℝ := by
    rw [hax, hn]
    exact B.incoming n x hx
  have hc : ContinuousAt (fun y => ⟪B.u n y, N (a y)⟫_ℝ) x :=
    hv.continuousAt.inner hNa.continuousAt
  have law : ∀ᶠ y in 𝓝 x, r y = B.d n y ∧ a y = B.p (n+1) y ∧
      N (a y) = O.normal (B.p (n+1) y) := by
    have hall := ha.continuousAt.tendsto
    rw [hax] at hall
    filter_upwards [B.domain.mem_nhds hx, hrG, hall.eventually chartLaw,
      hc.eventually (lt_mem_nhds pos)] with y hy zy hY hpos
    have wall : a y ∈ frontier O.body := hY.1.mp zy
    have hn' := hY.2.1 wall
    change 0 < ⟪B.u n y,N (a y)⟫_ℝ at hpos
    rw [hn'] at hpos
    have hpre := B.wall n y hy
    have hinc := B.incoming n y hy
    rw [B.step n y hy] at hpre hinc
    have er : r y = B.d n y :=
      unique_outgoing_end (p := B.p n y) (s := r y) (u := B.u n y) wall hpre hpos hinc
    have ep : a y = B.p (n+1) y := by unfold a; rw [er, B.step n y hy]
    exact ⟨er, ep, hn'.trans (congrArg O.normal ep)⟩
  refine ⟨hr.congr (law.mono fun _ h => h.1), ha.congr (law.mono fun _ h => h.2.1),
    (analytic_bounce hv hNa).congr ?_⟩
  filter_upwards [B.domain.mem_nhds hx, law] with y hy h
  simp only [Function.comp_apply, h.2.2, B.reflect n y hy]

theorem analytic (reg : Regular O) : B.Analytic := by
  have h (n : ℕ) : AnalyticOnNhd ℝ (B.p n) B.J ∧ AnalyticOnNhd ℝ (B.u n) B.J := by
    induction n with
    | zero =>
      refine ⟨B.start, fun x hx => ?_⟩
      have ha : AnalyticAt ℝ (fun _ : ℝ => v) x := analyticAt_const
      exact ha.congr ((B.domain.eventually_mem hx).mono fun y hy => (B.initial y hy).symm)
    | succ n ih =>
      have h' (x : ℝ) (hx : x ∈ B.J) := (B.analytic_step reg hx (ih.1 x hx) (ih.2 x hx)).2
      exact ⟨fun x hx => (h' x hx).1, fun x hx => (h' x hx).2⟩
  exact ⟨fun n => (h n).1, fun n => (h n).2,
    fun n x hx => (B.analytic_step reg hx ((h n).1 x hx) ((h n).2 x hx)).1⟩

end Rays
end Billiards.AnalyticObstruction
