/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformSmoothness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Identities on a uniform neighborhood

A local intertwining relation on each plaque need not hold on a common
domain. Here both the domain of an identity and the smallness of changes
of variables are uniform over the plaque centers.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι κ E F G : Type*}
  [NormedAddCommGroup E]
  [NormedAddCommGroup F]
  [NormedAddCommGroup G]

/-- A property holds throughout some ball of positive radius independent of the index. -/
def UniformNear (P : ι → E → Prop) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ i, ∀ x ∈ ball (0 : E) r, P i x

/-- A family takes sufficiently small balls to arbitrarily small balls, uniformly. -/
def UniformSmall (f : ι → E → F) : Prop :=
  ∀ R : ℝ, 0 < R → UniformNear (fun i x ↦ f i x ∈ ball 0 R)

variable {P Q : ι → E → Prop} {f : ι → E → F} {g : ι → F → G}

theorem UniformNear.zero (h : UniformNear P) (i : ι) : P i 0 := by
  obtain ⟨_, hr, h⟩ := h
  exact h i 0 (mem_ball_self hr)

theorem UniformNear.mono (h : UniformNear P) (hk : ∀ i x, P i x → Q i x) :
    UniformNear Q := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, fun i x hx ↦ hk i x (h i x hx)⟩

theorem UniformNear.and (h : UniformNear P) (k : UniformNear Q) :
    UniformNear (fun i x ↦ P i x ∧ Q i x) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨min r s, lt_min hr hs, fun i x hx ↦
    ⟨h i x (ball_subset_ball (min_le_left _ _) hx),
      k i x (ball_subset_ball (min_le_right _ _) hx)⟩⟩

theorem UniformNear.comp {p : ι → F → Prop} (h : UniformNear p) (hf : UniformSmall f) :
    UniformNear (fun i x ↦ p i (f i x)) := by
  obtain ⟨r, hr, h⟩ := h
  exact (hf r hr).mono fun i _ hx ↦ h i _ hx

theorem UniformSmall.zero (hf : UniformSmall f) (i : ι) : f i 0 = 0 := by
  by_contra hn
  have h := (hf _ (norm_pos_iff.mpr hn)).zero i
  exact (lt_irrefl _) (by simpa only [mem_ball, dist_zero_right] using h)

theorem UniformSmall.comp (hg : UniformSmall g) (hf : UniformSmall f) :
    UniformSmall (fun i ↦ g i ∘ f i) :=
  fun R hR ↦ (hg R hR).comp hf

theorem UniformSmall.prodMk {h : ι → E → G} (hf : UniformSmall f) (hh : UniformSmall h) :
    UniformSmall (fun i x ↦ (f i x, h i x)) := by
  intro R hR
  refine ((hf R hR).and (hh R hR)).mono fun i x hx ↦ ?_
  simpa only [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] using hx

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- On an open ball we can work with ordinary derivatives. -/
theorem UniformlySmooth.bounds (hf : UniformlySmooth f) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, ∀ x ∈ ball (0 : E) r, ContDiffAt ℝ ∞ (f i) x) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ i, ∀ x ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C := by
  obtain ⟨r, hr, h, H⟩ := hf
  exact ⟨r, hr, fun i _ hx ↦ (h i).contDiffAt (isOpen_ball.mem_nhds hx), H⟩

theorem UniformlySmooth.at_zero (hf : UniformlySmooth f) (i : ι) :
    ContDiffAt ℝ ∞ (f i) 0 := by
  obtain ⟨_, hr, h, _⟩ := hf.bounds
  exact h i 0 (mem_ball_self hr)

theorem UniformlySmooth.fderiv_zero (hf : UniformlySmooth f) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ‖fderiv ℝ (f i) 0‖ ≤ C := by
  obtain ⟨_, hr, _, h⟩ := hf
  obtain ⟨C, hC, h⟩ := h 1
  exact ⟨C, hC, fun i ↦ by
    simpa only [norm_iteratedFDeriv_one] using h i 0 (mem_ball_self hr)⟩

/-- A uniform first derivative bound controls the image of small balls. -/
theorem UniformlySmooth.small (hf : UniformlySmooth f) (hz : ∀ i, f i 0 = 0) :
    UniformSmall f := by
  obtain ⟨r, hr, hd, h⟩ := hf.bounds
  obtain ⟨C, hC, h⟩ := h 1
  simp only [norm_iteratedFDeriv_one] at h
  intro R hR
  refine ⟨min r (R / C), lt_min hr (div_pos hR hC), fun i x hx ↦ ?_⟩
  obtain ⟨hx', hx''⟩ := lt_min_iff.mp (mem_ball.mp hx)
  have hb := (convex_ball (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hd i z hz).differentiableAt (by simp)) (h i) (mem_ball_self hr)
    (mem_ball.mpr hx')
  rw [hz, sub_zero, sub_zero, mul_comm] at hb
  rw [dist_zero_right] at hx''
  rw [mem_ball, dist_zero_right]
  exact hb.trans_lt ((lt_div_iff₀ hC).mp hx'')

/-- Smoothness and its bounds depend only on a common neighborhood. -/
theorem UniformlySmooth.congr {h : ι → E → F} (hf : UniformlySmooth f)
    (he : UniformNear (fun i x ↦ f i x = h i x)) : UniformlySmooth h := by
  obtain ⟨r, hr, hd, hb⟩ := hf
  obtain ⟨s, hs, he⟩ := he
  refine ⟨min r s, lt_min hr hs, ?_, fun k ↦ ?_⟩
  · intro i
    exact ((hd i).mono (ball_subset_ball (min_le_left _ _))).congr
      fun x hx ↦ (he i x (ball_subset_ball (min_le_right _ _) hx)).symm
  obtain ⟨C, hC, h⟩ := hb k
  refine ⟨C, hC, fun i x hx ↦ ?_⟩
  have eq := Filter.eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (ball_subset_ball (min_le_right r s) hx)) (he i)
  rw [← (eq.iteratedFDeriv ℝ k).eq_of_nhds]
  exact h i x (ball_subset_ball (min_le_left _ _) hx)

end SmoothDynamics.RankOne
