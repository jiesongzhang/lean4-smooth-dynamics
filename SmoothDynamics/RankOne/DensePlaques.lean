/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SmoothLimit
public import Mathlib.Topology.MetricSpace.ProperSpace
import SmoothDynamics.RankOne.SummableDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences

/-!
# Smooth dependence along plaques with dense smooth centers

Local uniform convergence of the values transfers the bounds from a
dense set of centers. The first derivative then has the same local
uniform dependence, so the argument can be iterated in operator norm.
Only the plaque variable is differentiated. For retractions this gives
a continuous family of projections onto the tangent images.
-/

@[expose] public section

open Filter Metric
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

universe u

variable {X : Type*} [MetricSpace X]

/-- The domain is a common open part of a plaque chart. No bound on the
values themselves is needed. -/
structure DensePlaques {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : X → E → F) (d : Set X)
    (s : Set E) (C : ℕ → ℝ) : Prop where
  dense : Dense d
  local_uniform : ∀ x y, y ∈ s → ∃ r : ℝ, 0 < r ∧ ball y r ⊆ s ∧
    TendstoUniformlyOn H (H x) (𝓝 x) (ball y r)
  smooth_on_dense : ∀ x ∈ d, ∀ y ∈ s, ContDiffAt ℝ ∞ (H x) y
  bound_on_dense : ∀ k, 0 < k → ∀ x ∈ d, ∀ y ∈ s, ‖iteratedFDeriv ℝ k (H x) y‖ ≤ C k

namespace DensePlaques

section Uniform

variable {E F : Type*} [MetricSpace E] [MetricSpace F]
  {H : X → E → F} {s : Set E} {y : E}

/-- Joint continuity at the points of a compact fiber suffices for local
uniform convergence as the center varies. -/
theorem uniform_on_compact (x : X) (hs : IsCompact s)
    (hc : ∀ z ∈ s, ContinuousAt (Function.uncurry H) (x, z)) :
    TendstoUniformlyOn H (H x) (𝓝 x) s := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  let U := {p : X × E | dist (H x p.2) (H p.1 p.2) < ε}
  have hsub : ({x} : Set X) ×ˢ s ⊆ interior U := by
    rintro ⟨a, z⟩ ⟨ha, hz⟩
    change a = x at ha
    subst a
    have h₁ : ContinuousAt (fun p : X × E => H x p.2) (x, z) :=
      (hc z hz).comp (f := fun p : X × E => (x, p.2)) (x := (x, z))
        (continuousAt_const.prodMk continuousAt_snd)
    have h₂ : ContinuousAt (fun p : X × E => dist (H x p.2) (H p.1 p.2)) (x, z) :=
      h₁.tendsto.dist (hc z hz).tendsto
    have hlt : dist (H x z) (H x z) < ε := by rwa [dist_self]
    exact mem_interior_iff_mem_nhds.mpr (h₂.tendsto (gt_mem_nhds hlt))
  obtain ⟨u, v, hu, _, hxu, hsv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior hsub
  have hx : x ∈ u := hxu (Set.mem_singleton x)
  filter_upwards [hu.mem_nhds hx] with a ha
  intro z hz
  exact interior_subset (huv (show (a, z) ∈ u ×ˢ v from ⟨ha, hsv hz⟩))

private theorem joint_of_uniform {V : Type*} [MetricSpace V] {G : X → E → V} {x : X}
    (hs : s ∈ 𝓝 y) (ht : TendstoUniformlyOn G (G x) (𝓝 x) s) (hc : ContinuousAt (G x) y) :
    ContinuousAt (Function.uncurry G) (x, y) := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h₁ := Metric.tendstoUniformlyOn_iff.mp ht (ε / 2) (half_pos hε)
  have h₂ := Metric.tendsto_nhds.mp hc.tendsto (ε / 2) (half_pos hε)
  have h₃ : ∀ᶠ z in 𝓝 y, z ∈ s := hs
  filter_upwards [h₁.prodMk_nhds (h₃.and h₂)] with p hp
  have hdist := hp.1 p.2 hp.2.1
  rw [dist_comm] at hdist
  exact (dist_triangle (G p.1 p.2) (G x p.2) (G x y)).trans_lt
    ((add_lt_add hdist hp.2.2).trans_eq (add_halves ε))

end Uniform

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : X → E → F} {d : Set X} {s : Set E} {C : ℕ → ℝ} {y : E}

/-- In a proper plaque chart, joint continuity supplies the required
local uniform convergence by restriction to smaller closed balls. -/
theorem of_continuousAt [ProperSpace E] (hd : Dense d) (hs : IsOpen s)
    (hc : ∀ x y, y ∈ s → ContinuousAt (Function.uncurry H) (x, y))
    (hf : ∀ x ∈ d, ∀ y ∈ s, ContDiffAt ℝ ∞ (H x) y)
    (hb : ∀ k, 0 < k → ∀ x ∈ d, ∀ y ∈ s, ‖iteratedFDeriv ℝ k (H x) y‖ ≤ C k) :
    DensePlaques H d s C := by
  refine ⟨hd, ?_, hf, hb⟩
  intro x y hy
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hy)
  have hcl : closedBall y (r / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hr)).trans hsub
  exact ⟨r / 2, half_pos hr, ball_subset_closedBall.trans hcl,
    (uniform_on_compact (H := H) x (isCompact_closedBall y (r / 2))
      (fun z hz => hc x z (hcl hz))).mono ball_subset_closedBall⟩

section Complete

variable [CompleteSpace F]

/-- Pass to a sequence of dense centers separately at each center. The
constants on the whole domain are unchanged. -/
theorem smooth_with_bounds (P : DensePlaques H d s C) (x : X) :
    ∀ y ∈ s, ContDiffAt ℝ ∞ (H x) y ∧
      ∀ k, 0 < k → ‖iteratedFDeriv ℝ k (H x) y‖ ≤ C k := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (P.dense x)
  refine smooth_limit_with_bounds (s := s) (C := C) (f := fun n => H (u n)) (g := H x)
    (fun n => P.smooth_on_dense _ (hu n)) (fun k hk n => P.bound_on_dense k hk _ (hu n)) ?_
  intro y hy
  obtain ⟨r, hr, hsub, hlim⟩ := P.local_uniform x y hy
  exact ⟨r, hr, hsub, hlim.seq_tendstoUniformlyOn u ht⟩

theorem continuousAt (P : DensePlaques H d s C) (x : X) (hy : y ∈ s) :
    ContinuousAt (Function.uncurry H) (x, y) := by
  obtain ⟨r, hr, _, ht⟩ := P.local_uniform x y hy
  exact joint_of_uniform (ball_mem_nhds _ hr) ht (P.smooth_with_bounds x y hy).1.continuousAt

/-- Taking one plaque derivative preserves the hypotheses, shifting the
sequence of bounds by one. -/
theorem derivative (P : DensePlaques H d s C) :
    DensePlaques (fun x => fderiv ℝ (H x)) d s (fun k => C (k + 1)) := by
  refine ⟨P.dense, ?_, ?_, ?_⟩
  · intro x y hy
    obtain ⟨r, hr, hsub, ht⟩ := P.local_uniform x y hy
    have h₂ := (P.smooth_with_bounds x y hy).2 2 (by decide)
    have hC : 0 ≤ C 2 := (norm_nonneg _).trans h₂
    refine ⟨r / 2, half_pos hr, (ball_subset_ball (half_lt_self hr).le).trans hsub, ?_⟩
    refine tendstoUniformlyOn_of_seq_tendstoUniformlyOn ?_
    intro u hu
    exact (uniform_limit_fderiv (x := y) (f := fun n => H (u n)) (g := H x) hr hC
      (fun n z hz => (P.smooth_with_bounds (u n) z (hsub hz)).1)
      (fun n z hz => (P.smooth_with_bounds (u n) z (hsub hz)).2 2 (by decide))
      (ht.seq_tendstoUniformlyOn u hu)).2
  · intro x hx z hz
    exact (P.smooth_on_dense x hx z hz).fderiv_right (by simp)
  · intro k _ x hx z hz
    rw [norm_iteratedFDeriv_fderiv]
    exact P.bound_on_dense (k + 1) (Nat.succ_pos k) x hx z hz

/-- Every derivative converges locally uniformly in operator norm, with a
neighborhood allowed to depend on the order. -/
theorem uniform_iteratedFDeriv (P : DensePlaques H d s C) (k : ℕ) (x : X) (hy : y ∈ s) :
    ∃ r : ℝ, 0 < r ∧ ball y r ⊆ s ∧
      TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (H a)) (iteratedFDeriv ℝ k (H x))
        (𝓝 x) (ball y r) := by
  induction k generalizing F C with
  | zero =>
    obtain ⟨r, hr, hsub, ht⟩ := P.local_uniform x y hy
    refine ⟨r, hr, hsub, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with a ha
    intro z hz
    rw [dist_iteratedFDeriv_zero]
    exact ha z hz
  | succ k ih =>
    obtain ⟨r, hr, hsub, ht⟩ := ih (F := E →L[ℝ] F) (H := fun a => fderiv ℝ (H a))
      (C := fun j => C (j + 1)) P.derivative
    refine ⟨r, hr, hsub, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with a ha
    intro z hz
    rw [dist_iteratedFDeriv_succ]
    exact ha z hz

/-- The two variables may vary simultaneously. -/
theorem continuousAt_iteratedFDeriv (P : DensePlaques H d s C) (k : ℕ) (x : X) (hy : y ∈ s) :
    ContinuousAt (fun p : X × E => iteratedFDeriv ℝ k (H p.1) p.2) (x, y) := by
  obtain ⟨r, hr, _, ht⟩ := P.uniform_iteratedFDeriv k x hy
  exact joint_of_uniform (ball_mem_nhds _ hr) ht
    ((P.smooth_with_bounds x y hy).1.differentiableAt_iteratedFDeriv (m := k)
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k)).continuousAt

/-- All orders converge uniformly on any chosen compact subset of the
chart. This step uses compactness only of that subset. -/
theorem uniform_iteratedFDeriv_on_compact (P : DensePlaques H d s C) (k : ℕ) (x : X)
    {t : Set E} (ht : IsCompact t) (hts : t ⊆ s) :
    TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (H a)) (iteratedFDeriv ℝ k (H x))
      (𝓝 x) t :=
  uniform_on_compact (H := fun a => iteratedFDeriv ℝ k (H a)) x ht
    (fun _ hz => P.continuousAt_iteratedFDeriv k x (hts hz))

theorem continuousAt_fderiv (P : DensePlaques H d s C) (x : X) (hy : y ∈ s) :
    ContinuousAt (fun p : X × E => fderiv ℝ (H p.1) p.2) (x, y) :=
  P.derivative.continuousAt x hy

theorem continuous_fderiv (P : DensePlaques H d s C) (hy : y ∈ s) :
    Continuous (fun x => fderiv ℝ (H x) y) :=
  continuous_iff_continuousAt.mpr fun x =>
    (P.continuousAt_fderiv x hy).comp (f := fun a : X => (a, y)) (x := x)
      (continuousAt_id.prodMk continuousAt_const)

end Complete

section Retraction

variable [CompleteSpace E] {R : X → E → E}

/-- An identity of retractions extends wherever both evaluations stay in
the plaque chart at the limiting center. -/
theorem idempotent (P : DensePlaques R d s C)
    (hid : ∀ a ∈ d, ∀ z ∈ s, R a (R a z) = R a z) (x : X)
    (hy : y ∈ s) (hRy : R x y ∈ s) : R x (R x y) = R x y := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (P.dense x)
  have h₁ : Tendsto (fun n => R (u n) y) atTop (𝓝 (R x y)) :=
    (P.continuousAt x hy).tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)
  have h₂ : Tendsto (fun n => R (u n) (R (u n) y)) atTop (𝓝 (R x (R x y))) :=
    (P.continuousAt x hRy).tendsto.comp (ht.prodMk_nhds h₁)
  rw [show (fun n => R (u n) (R (u n) y)) = fun n => R (u n) y from
    funext fun n => hid (u n) (hu n) y hy] at h₂
  exact tendsto_nhds_unique h₂ h₁

/-- At a common fixed point of the dense retractions, the derivatives
form a continuous family of linear projections over all centers. -/
theorem tangent_projections (P : DensePlaques R d s C) (hy : y ∈ s)
    (hfix : ∀ a ∈ d, R a y = y) (hid : ∀ a ∈ d, ∀ z ∈ s, R a (R a z) = R a z) :
    Continuous (fun x => fderiv ℝ (R x) y) ∧
      ∀ x, R x y = y ∧ (fderiv ℝ (R x) y).comp (fderiv ℝ (R x) y) = fderiv ℝ (R x) y := by
  refine ⟨P.continuous_fderiv hy, ?_⟩
  intro x
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (P.dense x)
  have h₁ : Tendsto (fun n => R (u n) y) atTop (𝓝 (R x y)) :=
    (P.continuousAt x hy).tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)
  rw [show (fun n => R (u n) y) = fun _ => y from funext fun n => hfix _ (hu n)] at h₁
  have hxy : R x y = y := tendsto_nhds_unique h₁ tendsto_const_nhds
  refine ⟨hxy, ?_⟩
  obtain ⟨r, hr, hsub, _⟩ := P.local_uniform x y hy
  have hs : s ∈ 𝓝 y := Filter.mem_of_superset (ball_mem_nhds _ hr) hsub
  have hD := ((P.smooth_with_bounds x y hy).1.differentiableAt (by simp)).hasFDerivAt
  have hD' : HasFDerivAt (R x) (fderiv ℝ (R x) y) (R x y) := by rwa [hxy]
  have hmem : ∀ᶠ z in 𝓝 y, R x z ∈ s :=
    hD.continuousAt.tendsto (show s ∈ 𝓝 (R x y) by rwa [hxy])
  have he : R x =ᶠ[𝓝 y] R x ∘ R x := by
    filter_upwards [hs, hmem] with z hz hRz
    exact (P.idempotent hid x hz hRz).symm
  exact ((hD'.comp y hD).congr_of_eventuallyEq he).unique hD

end Retraction

end DensePlaques

end SmoothDynamics.RankOne
