/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseSlice
import Mathlib.Tactic.Positivity

/-!
# Uniform unit disks after a sufficiently small dilation

The source and target spaces of the same family can be different.
All small positive scales work at once. This allows one common scale
to enforce the chart, transport, and contraction conditions.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- A decreasing choice of scales preserves every common local condition. -/
theorem scaled_eventually {P : E → Prop} (h : ∀ᶠ z in 𝓝 (0 : E), P z) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ z ∈ ball (0 : E) 1, P (a • z) := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with a ha ha'
  exact fun _ hz ↦ hs (dilate_mem ha (le_of_lt ha') hz)

/-- All derivative bounds, including order zero, on the unit disk.
The maps are allowed to depend discontinuously on the center. -/
structure UnitDisk (f : X → J → E) : Prop where
  zero : ∀ x, f x 0 = 0
  smooth : ∀ x, ∀ z ∈ ball 0 1, ContDiffAt ℝ ∞ (f x) z
  bounds : ∀ j : ℕ, ∃ C : ℝ, ∀ x, ∀ z ∈ ball 0 1, ‖iteratedFDeriv ℝ j (f x) z‖ ≤ C

theorem UnitDisk.target {f : X → J → E} (h : UnitDisk f) (b : ℝ) :
    UnitDisk (fun x z ↦ b • f x z) := by
  refine ⟨fun x ↦ by simp [h.zero], fun x z hz ↦ contDiffAt_const.smul (h.smooth x z hz), ?_⟩
  intro j
  obtain ⟨C, hc⟩ := h.bounds j
  refine ⟨‖b‖ * C, fun x z hz ↦ ?_⟩
  have hd : ContDiffAt ℝ (j : WithTop ℕ∞) (f x) z := (h.smooth x z hz).of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' hd, norm_smul]
  exact mul_le_mul_of_nonneg_left (hc x z hz) (norm_nonneg _)

theorem UnitDisk.lipschitz {f : X → J → E} (h : UnitDisk f) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, ∀ u ∈ ball (0 : J) 1, ∀ v ∈ ball (0 : J) 1,
      ‖f x u - f x v‖ ≤ L * ‖u - v‖ := by
  obtain ⟨C, hc⟩ := h.bounds 1
  refine ⟨|C| + 1, by positivity, fun x u hu v hv ↦ ?_⟩
  apply (convex_ball (0 : J) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (h.smooth x z hz).differentiableAt (by simp)) _ hv hu
  intro z hz
  rw [← norm_iteratedFDeriv_one]
  exact (hc x z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem Leafwise.disks {f : X → J → E} (h : Leafwise f) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, UnitDisk (fun x z ↦ f x (a • z)) := by
  obtain ⟨A, hA⟩ := h.regular
  have hu : ∀ᶠ z in 𝓝 (0 : J), ∀ x, ‖f x z‖ < 1 := by
    have ht : ∀ᶠ z in 𝓝 (0 : E), z ∈ ball 0 1 := ball_mem_nhds _ one_pos
    simpa only [mem_ball, dist_zero_right] using h.small ht
  filter_upwards [scaled_eventually hA, scaled_eventually hu] with a ha h₁
  refine ⟨fun x ↦ by simp [h.zero], fun x z hz ↦
    (ha z hz x).1.comp z (contDiffAt_const.smul contDiffAt_id), ?_⟩
  rintro (_ | j)
  · refine ⟨1, fun x z hz ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact (h₁ z hz x).le
  · refine ⟨‖a ^ (j + 1)‖ * A (j + 1), fun x z hz ↦ ?_⟩
    rw [iteratedFDeriv_dilation, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left ((ha z hz x).2 _ (Nat.succ_pos _)) (norm_nonneg _)

theorem Leafwise.rescaled_disks {f : X → J → J} (h : Leafwise f) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, UnitDisk (rescaled f a) :=
  h.disks.mono fun a ha ↦ ha.target a⁻¹


end SmoothDynamics.RankOne.Coarse
