/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.FrameWalk
public import SmoothDynamics.RankOne.FrameImprovement
public import SmoothDynamics.RankOne.UniformLinear
public import SmoothDynamics.RankOne.UniformCampanato
import Mathlib.Tactic.Linarith

/-!
# Separate smoothness in spanning directions

This is the uniform chart form of the spanning plaques lemma of §3.5.
Only the first velocities need to vary Hölder continuously in the
base point. Neither integrability of the varying directions nor
continuous dependence of the higher derivatives is assumed. The final
radius works for every derivative order and for all members of the family.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace FrameFamily

variable {U : Set E} {d : ℕ} {ι : Type*} (G : FrameFamily ι U d)

/-- Each iteration gains the full Hölder exponent. Keeping the
conclusion on every strictly smaller ball makes the domain of the
final estimate independent of the number of iterations. -/
theorem flat {f : ι → E → ℝ} (h : G.Along f) {a : E} {ρ L : ℝ}
    (ha : ball a ρ ⊆ U) (hL : 0 < L)
    (hf : ∀ j, ∀ x ∈ ball a ρ, ∀ y ∈ ball a ρ, |f j x - f j y| ≤ L * ‖x - y‖)
    (k : ℕ) {t : ℝ} (ht : t < ρ) : FlatAt f a t (1 + k * G.η) := by
  induction k generalizing t with
  | zero => simpa using flat_one ht hL hf
  | succ k ih =>
    obtain ⟨u, hu, hu'⟩ := exists_between ht
    have hs : 1 ≤ 1 + (k : ℝ) * G.η := le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) G.pos.le)
    obtain ⟨R, C, N, P, hR, _, hP⟩ := G.patch_gain h ha hu' hs (ih hu')
    obtain ⟨A, hA, he⟩ := PatchApprox.uniform_lipschitz_error hP (by linarith [G.pos])
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact flat_of_remainder hP hu (by linarith [G.pos]) hR ht hL hf hA he

/-- Uniform approximation to any prescribed order on the same interior ball. -/
theorem approximate {f : ι → E → ℝ} (h : G.Along f) {a : E} {ρ L : ℝ}
    (ha : ball a ρ ⊆ U) (hL : 0 < L)
    (hf : ∀ j, ∀ x ∈ ball a ρ, ∀ y ∈ ball a ρ, |f j x - f j y| ≤ L * ‖x - y‖)
    (n : ℕ) (hρ : 0 < ρ) :
    ∃ (s R C : ℝ) (N : ℕ) (P : ι → E → ℝ → E → ℝ), (n : ℝ) < s ∧ R ≤ ρ - ρ / 2 ∧
      ∀ j, PatchApprox (ball a (ρ / 2)) s R C N (f j) (P j) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) / G.η)
  have hkn := (div_lt_iff₀ G.pos).mp hk
  have hs : 1 ≤ 1 + (k : ℝ) * G.η := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) G.pos.le)
  obtain ⟨R, C, N, P, _, hr, hp⟩ := G.patch_gain h ha (half_lt_self hρ) hs
    (G.flat h ha hL hf k (half_lt_self hρ))
  exact ⟨_, R, C, N, P, by linarith [G.pos], hr, hp⟩

variable [FiniteDimensional ℝ E]

/-- Interior estimates for scalar observations, in centered coordinates. -/
theorem scalar_bounds {f : ι → E → ℝ} (hc : ∀ j, ContinuousOn (f j) U) (h : G.Along f)
    {a : E} (ha : U ∈ 𝓝 a) {M : ℝ} (hM : ∀ j, |f j a| ≤ M) :
    UniformlySmooth (fun j v ↦ f j (a + v)) := by
  obtain ⟨R, hR, hU⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨b, L, hb, hL, hLip⟩ := G.local_lipschitz hc h ha
  let ρ := min R b
  have hρ : 0 < ρ := lt_min hR hb
  have hin : ball a ρ ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hU
  have hsub : ball a ρ ⊆ ball a b := ball_subset_ball (min_le_right _ _)
  have hl (j) (x) (hx : x ∈ ball a ρ) (y) (hy : y ∈ ball a ρ) :
      |f j x - f j y| ≤ L * ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using hLip j x (hsub hx) y (hsub hy)
  have hbound (j) (x) (hx : x ∈ ball a ρ) : |f j x| ≤ L * ρ + M := by
    have h₁ := hl j x hx a (mem_ball_self hρ)
    rw [← dist_eq_norm] at h₁
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le hL.le)
    rw [← Real.norm_eq_abs]
    exact (norm_le_norm_sub_add _ (f j a)).trans (by
      simpa only [Real.norm_eq_abs] using add_le_add h₂ (hM j))
  have hshift (v : E) (hv : v ∈ ball 0 (ρ / 2)) : a + v ∈ ball a (ρ / 2) := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hv
  refine ⟨ρ / 2, half_pos hρ, ?_, ?_⟩
  · intro j
    have hs : ContDiffOn ℝ ∞ (f j) (ball a (ρ / 2)) := by
      apply smooth_of_patchApprox isOpen_ball
      intro n
      obtain ⟨s, r, C, N, P, hn, _, hP⟩ := G.approximate h hin hL hl n hρ
      exact ⟨s, r, C, N, P j, hn, hP j⟩
    exact hs.comp (contDiffOn_const.add contDiffOn_id) (fun v hv ↦ hshift v hv)
  · intro n
    obtain ⟨s, r, C, N, P, hn, hr, hP⟩ := G.approximate h hin hL hl n hρ
    have hh (j) (x) (hx : x ∈ ⋃ y ∈ ball a (ρ / 2), ball y r) :
        |f j x| ≤ L * ρ + M := by
      obtain ⟨y, hy⟩ := mem_iUnion.mp hx
      obtain ⟨hy, hx⟩ := mem_iUnion.mp hy
      apply hbound
      rw [mem_ball] at hy hx ⊢
      exact (dist_triangle _ y _).trans_lt (by linarith)
    obtain ⟨D, hD, hd⟩ := PatchApprox.uniform_derivative hP isOpen_ball hn hh
    refine ⟨D, hD, fun j v hv ↦ ?_⟩
    rw [iteratedFDeriv_comp_add_left]
    exact hd j _ (hshift v hv)

/-- The spanning estimate is uniform across a family of vector-valued
observations and a family of moving frames. The order-zero bound at
the center also covers dimension zero, when there are no test curves. -/
theorem interior [FiniteDimensional ℝ F] {f : ι → E → F}
    (hc : ∀ j, ContinuousOn (f j) U) (h : G.Along f)
    {a : E} (ha : U ∈ 𝓝 a) {M : ℝ} (hM : ∀ j, ‖f j a‖ ≤ M) :
    UniformlySmooth (fun j v ↦ f j (a + v)) := by
  apply UniformlySmooth.of_observables
  intro L
  have hL (j : ι) : |L (f j a)| ≤ ‖L‖ * M := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _))
  exact G.scalar_bounds (fun j ↦ L.continuous.comp_continuousOn (hc j))
    (UniformlySmooth.postlinear h L) ha hL

end FrameFamily

end SmoothDynamics.RankOne
