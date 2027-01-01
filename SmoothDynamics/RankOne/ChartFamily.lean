/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.InverseBranch
public import SmoothDynamics.RankOne.InverseBounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Smooth families of straightening charts and inverse branches

The estimates in this file are uniform in the center. The only continuity
assumption on the original family is local uniform convergence of its
values. For the inverse branches it is enough to compare the forward
maps at a single fixed preimage.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℝ} {f e : X → E → E}

omit [NormedSpace ℝ E] in
/-- Continuity of an inverse family uses parameter continuity of the
forward maps only at fixed points of the source chart. -/
theorem continuous_inverse_family
    (hc : ∀ z ∈ ball 0 r, Continuous (fun i ↦ f i z))
    (hl : ∀ i, ∀ z ∈ closedBall 0 r, ∀ w ∈ closedBall 0 r, ‖z - w‖ ≤ 2 * ‖f i z - f i w‖)
    (hm : ∀ i, MapsTo (e i) (ball 0 (r / 2)) (ball 0 r))
    (he : ∀ i, EqOn (f i ∘ e i) id (ball 0 (r / 2)))
    (x : X) {y : E} (hy : y ∈ ball 0 (r / 2)) :
    ContinuousAt (uncurry e) (x, y) := by
  have h : Continuous (fun p : X × E ↦ dist p.2 (f p.1 (e x y))) :=
    continuous_snd.dist ((hc _ (hm x hy)).comp continuous_fst)
  have hz : f x (e x y) = y := he x hy
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hs := h.tendsto (x, y)
  change Tendsto _ _ (𝓝 (dist y (f x (e x y)))) at hs
  rw [hz, dist_self] at hs
  have ht : ∀ᶠ p : X × E in 𝓝 (x, y), p.2 ∈ ball 0 (r / 2) :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hy)
  filter_upwards [hs.eventually (gt_mem_nhds (half_pos hε)), ht] with p hp hpy
  have ha := hl p.1 _ (ball_subset_closedBall (hm p.1 hpy)) _
    (ball_subset_closedBall (hm x hy))
  have he' : f p.1 (e p.1 p.2) = p.2 := he p.1 hpy
  rw [he'] at ha
  change dist p.2 (f p.1 (e x y)) < ε / 2 at hp
  change dist (e p.1 p.2) (e x y) < ε
  rw [dist_eq_norm] at hp ⊢
  linarith only [hp, ha]

/-- All positive derivatives of the chart are bounded in terms of the
corresponding derivative of the retraction and the norm of its projection. -/
theorem retractChart_bound {R : E → E} {P : E →L[ℝ] E} {z : E} {j : ℕ} {M B : ℝ}
    (hj : 0 < j) (hs : ContDiffAt ℝ ∞ R z) (hp : ‖P‖ ≤ M)
    (hb : ‖iteratedFDeriv ℝ j R z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (retractChart R P) z‖ ≤ M * B + ((1 + B) + M * (1 + B)) := by
  let u := (id : E → E) - R
  have hu : ContDiffAt ℝ ∞ u z := contDiffAt_id.sub hs
  have h₁ : ContDiffAt ℝ ∞ (P ∘ R) z := P.contDiff.contDiffAt.comp z hs
  have h₂ : ContDiffAt ℝ ∞ (P ∘ u) z := P.contDiff.contDiffAt.comp z hu
  have hM := (norm_nonneg _).trans hp
  have hl : ‖iteratedFDeriv ℝ j u z‖ ≤ 1 + B := by
    dsimp only [u]
    rw [iteratedFDeriv_sub_apply (i := j) contDiffAt_id (contDiffAt_infty.mp hs j)]
    exact (norm_sub_le _ _).trans (add_le_add (identity_derivative_bound z hj) hb)
  change ‖iteratedFDeriv ℝ j ((P ∘ R) + (u - (P ∘ u))) z‖ ≤ _
  rw [iteratedFDeriv_add_apply (i := j) (g := u - P ∘ u) (contDiffAt_infty.mp h₁ j)
    (contDiffAt_infty.mp (hu.sub h₂) j),
    iteratedFDeriv_sub_apply (i := j) (contDiffAt_infty.mp hu j) (contDiffAt_infty.mp h₂ j)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add hl ?_)))
  · exact (P.norm_iteratedFDeriv_comp_left (n := j) hs (by simp)).trans
      (mul_le_mul hp hb (norm_nonneg _) hM)
  · exact (P.norm_iteratedFDeriv_comp_left (n := j) hu (by simp)).trans
      (mul_le_mul hp hl (norm_nonneg _) hM)

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  {d : Set X} {v : X → E → E} {C : ℕ → ℝ}

/-- A single pair of radii, with smooth inverse branches varying
continuously in every derivative. Both bounds and convergence refer
to the plaque variable. -/
theorem DensePlaques.uniform_chart_pair (P : DensePlaques v d (ball 0 1) C)
    (hfix : ∀ x ∈ d, v x 0 = 0)
    (hid : ∀ x ∈ d, ∀ z ∈ ball 0 1, v x (v x z) = v x z) :
    ∃ (r : ℝ) (e : X → E → E) (B : ℕ → ℝ), 0 < r ∧ r < 1 ∧
      DensePlaques e d (ball 0 (r / 2)) B ∧
      ∀ i : X, MapsTo (e i) (ball 0 (r / 2)) (ball 0 r) ∧
        EqOn (retractChart (v i) (fderiv ℝ (v i) 0) ∘ e i) id (ball 0 (r / 2)) ∧
        ∀ z ∈ closedBall 0 r, ∀ w ∈ closedBall 0 r, ‖z - w‖ ≤
          2 * ‖retractChart (v i) (fderiv ℝ (v i) 0) z -
            retractChart (v i) (fderiv ℝ (v i) 0) w‖ := by
  obtain ⟨r, hr, h₁, ha⟩ := P.uniform_inverse hfix hid
  let L := fun i ↦ fderiv ℝ (v i) 0
  let f := fun i ↦ retractChart (v i) (L i)
  have hz : (0 : E) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hsub : ball (0 : E) r ⊆ ball 0 1 := ball_subset_ball h₁.le
  have hzero (i : X) : f i 0 = 0 := by
    have hm := ((P.tangent_projections hz hfix hid).2 i).1
    simp [f, retractChart, hm]
  have hf (i : X) (z : E) (h : z ∈ ball 0 r) : ContDiffAt ℝ ∞ (f i) z := by
    have hv := (P.smooth_with_bounds i z (hsub h)).1
    have hu : ContDiffAt ℝ ∞ ((id : E → E) - v i) z := contDiffAt_id.sub hv
    exact ((L i).contDiff.contDiffAt.comp z hv).add
      (hu.sub ((L i).contDiff.contDiffAt.comp z hu))
  have hc (z : E) (h : z ∈ ball 0 r) : Continuous (fun i ↦ f i z) := by
    have hv : Continuous (fun i ↦ v i z) :=
      continuous_iff_continuousAt.mpr fun i ↦
        (P.continuousAt i (hsub h)).comp (f := fun a : X ↦ (a, z)) (x := i)
          (continuousAt_id.prodMk continuousAt_const)
    have hu : Continuous (fun i ↦ z - v i z) := continuous_const.sub hv
    have hL : Continuous L := P.continuous_fderiv hz
    exact (hL.clm_apply hv).add (hu.sub (hL.clm_apply hu))
  choose e hm he hs hl using fun i ↦
    exists_smooth_half_inverse hr (hzero i) (hf i) (ha i).1 (ha i).2
  have hb (j : ℕ) (hj : 0 < j) :
      ∃ D : ℝ, ∀ i : X, ∀ y ∈ ball 0 (r / 2), ‖iteratedFDeriv ℝ j (f i) (e i y)‖ ≤ D := by
    refine ⟨C 1 * C j + ((1 + C j) + C 1 * (1 + C j)), ?_⟩
    intro i y hy
    have hp : ‖L i‖ ≤ C 1 := by
      dsimp only [L]
      rw [← norm_iteratedFDeriv_one]
      exact (P.smooth_with_bounds i 0 hz).2 1 zero_lt_one
    have hv := P.smooth_with_bounds i (e i y) (hsub (hm i hy))
    exact retractChart_bound hj hv.1 hp (hv.2 j hj)
  have hi := uniform_inverse_derivative_bounds (f := f) (e := e) isOpen_ball hs
    (fun i _ hy ↦ hf i _ (hm i hy)) he hl hb
  have hunif (k : ℕ) : ∃ D : ℝ, 0 < k → ∀ i : X, ∀ y ∈ ball 0 (r / 2),
      ‖iteratedFDeriv ℝ k (e i) y‖ ≤ D := by
    by_cases hk : 0 < k
    · obtain ⟨D, hD⟩ := hi k hk
      exact ⟨D, fun _ ↦ hD⟩
    · exact ⟨0, fun hk' ↦ (hk hk').elim⟩
  choose B hB using hunif
  refine ⟨r, e, B, hr, h₁, ?_, fun i ↦ ⟨hm i, he i, (ha i).2⟩⟩
  exact DensePlaques.of_continuousAt P.dense isOpen_ball
    (fun i _ hy ↦ continuous_inverse_family hc (fun a ↦ (ha a).2) hm he i hy)
    (fun i _ ↦ hs i) (fun k hk i _ ↦ hB k hk i)

end SmoothDynamics.RankOne
