/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.InteriorEstimates
public import SmoothDynamics.RankOne.SmoothLimit
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Choose

/-!
# Passing to a limit of smooth maps on moving frames

Uniform convergence of the values and uniform estimates on spanning
curves give convergence of all derivatives on compact subsets. There
is no hypothesis on the regularity of the limit or on a frame for it.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem convergence_on_ball [CompleteSpace F] {f : ℕ → E → F} {g : E → F}
    {a : E} {R : ℝ} (hR : 0 < R) (hd : ∀ j, ∀ y ∈ ball a R, ContDiffAt ℝ ∞ (f j) y)
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ j, ∀ y ∈ ball a R, ‖iteratedFDeriv ℝ k (f j) y‖ ≤ C)
    (ht : TendstoUniformlyOn f g atTop (ball a R)) (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (f j))
      (iteratedFDeriv ℝ k g) atTop (ball a r) := by
  induction k generalizing F R with
  | zero =>
    refine ⟨R, hR, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with j hj y hy
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.isometry.dist_eq _ _).trans_lt (hj y hy)
  | succ k ih =>
    obtain ⟨K, hK, h₂⟩ := hb 2
    have hl := (uniform_limit_fderiv hR hK.le hd h₂ ht).2
    have hs : ball a (R / 2) ⊆ ball a R := ball_subset_ball (half_lt_self hR).le
    have hb' (l : ℕ) : ∃ C : ℝ, 0 < C ∧
        ∀ j, ∀ y ∈ ball a (R / 2), ‖iteratedFDeriv ℝ l (fderiv ℝ (f j)) y‖ ≤ C := by
      obtain ⟨C, hC, h⟩ := hb (l + 1)
      refine ⟨C, hC, fun j y hy ↦ ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact h j y (hs hy)
    obtain ⟨r, hr, h⟩ := ih (half_pos hR)
      (fun j y hy ↦ (hd j y (hs hy)).fderiv_right (by simp)) hb' hl
    refine ⟨r, hr, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with j hj y hy
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).symm.isometry.dist_eq _ _).trans_lt
      (hj y hy)

/-- Sequence version of the chart argument of §8. It is enough to
control the approximating projections along their own frames.
The limit need not be part of the system of frames. -/
theorem FrameFamily.smooth_limit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set E} {d : ℕ} (G : FrameFamily ℕ U d) {f : ℕ → E → F} {g : E → F}
    (ho : IsOpen U) (hc : ∀ j, ContinuousOn (f j) U) (h : G.Along f)
    (ht : TendstoUniformlyOn f g atTop U) :
    ContDiffOn ℝ ∞ g U ∧ ∀ (K : Set E), IsCompact K → K ⊆ U → ∀ k : ℕ,
      TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (f j))
        (iteratedFDeriv ℝ k g) atTop K := by
  have hloc (a : E) (ha : a ∈ U) : ContDiffAt ℝ ∞ g a ∧ ∀ k : ℕ,
      ∃ r : ℝ, 0 < r ∧ TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (f j))
        (iteratedFDeriv ℝ k g) atTop (ball a r) := by
    obtain ⟨M, hM⟩ := (ht.tendsto_at ha).norm.bddAbove_range
    obtain ⟨R, hR, hd, hb⟩ := (G.interior hc h (ho.mem_nhds ha) (M := M)
      (fun j ↦ hM (mem_range_self j))).bounds
    obtain ⟨b, hb₀, hbU⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
    let r := min R b
    have hr : 0 < r := lt_min hR hb₀
    have hs : ball a r ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hbU
    have hm (y : E) (hy : y ∈ ball a r) : y - a ∈ ball (0 : E) R := by
      simpa only [mem_ball, dist_eq_norm, sub_zero] using
        (ball_subset_ball (min_le_left R b) hy)
    have hd' (j) (y) (hy : y ∈ ball a r) : ContDiffAt ℝ ∞ (f j) y := by
      have hh := (hd j _ (hm y hy)).comp (f := fun x ↦ x - a) y
        (contDiffAt_id.sub contDiffAt_const)
      simpa only [Function.comp_def, add_sub_cancel] using hh
    have hb' (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ j, ∀ y ∈ ball a r,
        ‖iteratedFDeriv ℝ k (f j) y‖ ≤ C := by
      obtain ⟨C, hC, h'⟩ := hb k
      refine ⟨C, hC, fun j y hy ↦ ?_⟩
      simpa only [iteratedFDeriv_comp_add_left, add_sub_cancel] using h' j _ (hm y hy)
    refine ⟨?_, convergence_on_ball hr hd' hb' (ht.mono hs)⟩
    choose C _ hC using hb'
    refine (smooth_limit_with_bounds (g := g) hd' (C := C) (fun k _ ↦ hC k)
      ?_ a (mem_ball_self hr)).1
    intro y hy
    obtain ⟨s, hs₀, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hy)
    exact ⟨s, hs₀, hsub, ht.mono (hsub.trans hs)⟩
  refine ⟨fun a ha ↦ (hloc a ha).1.contDiffWithinAt, fun K hK hsub k ↦ ?_⟩
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro a ha
  obtain ⟨r, hr, ht'⟩ := (hloc a (hsub ha)).2 k
  exact ⟨ball a r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr), ht'⟩

end SmoothDynamics.RankOne
