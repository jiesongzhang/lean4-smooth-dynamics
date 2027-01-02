/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CompactFiber
import Mathlib.Tactic.Linarith

/-!
# Small conjugacies for families in hyperbolic charts

The input is a local expression of a perturbed map based at another
nearby parameter, together with a first derivative test at the reference
parameter. The output is a homeomorphism, uniformly as close to the
identity as prescribed. No shadowing or stability theorem is assumed.
-/

@[expose] public section

open Metric Set Filter Function Topology

namespace SmoothDynamics.RankOne

variable {X T S V : Type*} [MetricSpace X] [TopologicalSpace T]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family in moving coordinates. In `Q (s,t) x` the map is `f t`
and the target chart is centered at `f s x`. The first derivative is
specified only at the reference zero section. -/
structure HyperbolicCharts (p : X → S × V → X) (A : BlockModel S V)
    (f : T → X ≃ₜ X) (a : T) where
  neighborhood : ProductNeighborhood p
  Q : T × T → X → S × V → S × V
  center : ∀ x, Q (a, a) x 0 = 0
  linear : ∀ x, fderiv ℝ (Q (a, a) x) 0 = A.linear
  continuous : ∀ x, ∀ᶠ z in 𝓝 (x, (a, a), (0 : S × V)),
    ContinuousAt (fun b : X × (T × T) × (S × V) ↦ Q b.2.1 b.1 b.2.2) z
  differentiable : ∀ x, ∀ᶠ z in 𝓝 (x, (a, a), (0 : S × V)),
    DifferentiableAt ℝ (Q z.2.1 z.1) z.2.2
  derivative : ∀ x, ContinuousAt
    (fun b : X × (T × T) × (S × V) ↦ fderiv ℝ (Q b.2.1 b.1) b.2.2)
    (x, (a, a), (0 : S × V))
  chart : ∀ x, ∀ᶠ z in 𝓝 (x, (a, a), (0 : (S × V) × (S × V))),
    (f z.2.1.2) (p z.1 z.2.2.1) = p ((f z.2.1.1) z.1) z.2.2.2 ↔
      Q z.2.1 z.1 z.2.2.1 = z.2.2.2

namespace HyperbolicCharts

variable [CompactSpace X] {p : X → S × V → X} {A : BlockModel S V}
    {f : T → X ≃ₜ X} {a : T} (C : HyperbolicCharts p A f a)

/-- Off-diagonal displacement tends to zero uniformly. -/
theorem small_at_zero {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (a, a), ∀ x, ‖C.Q t x 0‖ ≤ δ := by
  apply compact_fiber_eventually
  intro x
  have hc : ContinuousAt (fun y : X × (T × T) ↦ C.Q y.2 y.1 0) (x, a, a) :=
    (C.continuous x).self_of_nhds.comp (x := (x, a, a))
      (f := fun y : X × (T × T) ↦ (y.1, y.2, (0 : S × V)))
      (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const))
  exact (hc.norm.eventually (gt_mem_nhds (by simpa [C.center] using hδ))).mono
    fun _ ht ↦ ht.le

/-- The same derivative estimate handles the two directions of
comparison and the two self-comparisons. -/
theorem split_near {ε : ℝ} (hε : 0 < ε) (hk : A.rate + ε < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t : T × T in 𝓝 (a, a),
      ∃ D : SplitEquation p (f t.1) (f t.2) R (A.rate + ε),
        ∀ x, ‖D.step x 0‖ ≤ ‖C.Q t x 0‖ := by
  let P := fun (x : X) (t : T × T) (v : S × V) ↦
    ContinuousAt (fun b : X × (T × T) × (S × V) ↦ C.Q b.2.1 b.1 b.2.2) (x, t, v) ∧
    DifferentiableAt ℝ (C.Q t x) v ∧ ‖fderiv ℝ (C.Q t x) v - A.linear‖ ≤ ε
  have hp (x : X) : ∀ᶠ z in 𝓝 (x, (a, a), (0 : S × V)), P z.1 z.2.1 z.2.2 := by
    have he : ∀ᶠ z in 𝓝 (x, (a, a), (0 : S × V)),
        ‖fderiv ℝ (C.Q z.2.1 z.1) z.2.2 - A.linear‖ < ε :=
      ((C.derivative x).sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by simpa [C.linear] using hε))
    exact (C.continuous x).and ((C.differentiable x).and (he.mono fun _ hv ↦ hv.le))
  obtain ⟨R, hR, h⟩ := compact_fiber_ball (P := P) hp
  obtain ⟨D, hD, h'⟩ := compact_fiber_ball (a := (a, a))
    (P := fun x t (z : (S × V) × (S × V)) ↦
      f t.2 (p x z.1) = p (f t.1 x) z.2 ↔ C.Q t x z.1 = z.2) C.chart
  refine ⟨min R D, lt_min hR hD, ?_⟩
  filter_upwards [h, h'] with t ht he
  have hh (x) (v) (hv : v ∈ closedBall 0 (min R D)) :=
    ht x v (closedBall_subset_closedBall (min_le_left _ _) hv)
  refine A.split (lt_min hR hD) hε.le hk (C.Q t) ?_
    (fun x v hv ↦ (hh x v hv).2.1) (fun x v hv ↦ (hh x v hv).2.2) ?_
  · rintro ⟨x, v⟩ hx
    exact ((hh x v hx.2).1.comp (x := (x, v)) (f := fun z : X × (S × V) ↦ (z.1, t, z.2))
      (continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd))).continuousWithinAt
  · intro x v hv w hw
    apply he x (v, w)
    rw [mem_closedBall, Prod.dist_eq]
    exact (max_le (mem_closedBall.mp hv) (mem_closedBall.mp hw)).trans (min_le_right _ _)

variable [CompleteSpace S] [CompleteSpace V]

include C in
/-- Any two sufficiently nearby parameters have a small topological
conjugacy. Neither homeomorphism has to equal the reference map. -/
theorem conjugate_near {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : T × T in 𝓝 (a, a), ∃ e : X ≃ₜ X, Semiconj e (f t.1) (f t.2) ∧
      ∀ x, dist (e x) x < δ := by
  let ε := (1 - A.rate) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr A.rate_lt_one)
  have hk : A.rate + ε < 1 := by unfold ε; linarith [A.rate_lt_one]
  obtain ⟨R, hR, h⟩ := C.split_near hε hk
  obtain ⟨d, hd, hc⟩ := C.neighborhood.conjugacy_threshold hR hk hδ
  have hm := h.and (C.small_at_zero hd)
  have h₁ : Tendsto (fun t : T × T ↦ (t.1, t.1)) (𝓝 (a, a)) (𝓝 (a, a)) :=
    continuousAt_fst.prodMk continuousAt_fst
  have h₂ : Tendsto (fun t : T × T ↦ (t.2, t.2)) (𝓝 (a, a)) (𝓝 (a, a)) :=
    continuousAt_snd.prodMk continuousAt_snd
  have h₃ : Tendsto (fun t : T × T ↦ (t.2, t.1)) (𝓝 (a, a)) (𝓝 (a, a)) :=
    continuousAt_snd.prodMk continuousAt_fst
  filter_upwards [h₁.eventually h, h₂.eventually h, hm, h₃.eventually hm] with t ha hb hc' he
  obtain ⟨P, _⟩ := ha
  obtain ⟨Q, _⟩ := hb
  obtain ⟨⟨D, hD⟩, h₄⟩ := hc'
  obtain ⟨⟨D', hD'⟩, h₅⟩ := he
  exact hc _ _ P Q D D' (fun x ↦ (hD x).trans (h₄ x)) (fun x ↦ (hD' x).trans (h₅ x))

include C in
theorem conjugate {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 a, ∃ e : X ≃ₜ X, Semiconj e (f a) (f t) ∧ ∀ x, dist (e x) x < δ :=
  (show Tendsto (fun t ↦ (a, t)) (𝓝 a) (𝓝 (a, a)) from
    continuousAt_const.prodMk continuousAt_id).eventually (C.conjugate_near hδ)

end HyperbolicCharts

end SmoothDynamics.RankOne
