/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Logic.Function.Iterate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Propagating regularity from periodic centers

A composition equation pulls regularity back from a contracted ball.
At a periodic center, a sufficiently large multiple of the period sends
the whole plaque into any given neighborhood of the origin. We choose
this multiple separately for each finite order of differentiability.
-/

@[expose] public section

open Filter Metric Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : I → I} {v : I → E → F}
  {b : I → F → F} {c : I → E → E} {q : ℝ}

/-- A finite chain needs regularity only on the terminal ball. No
recurrence of the chart indices is required here. -/
theorem contDiffAt_of_contracted_ball (hq : 0 < q) (hq1 : q < 1)
    (hfix : ∀ i, c i 0 = 0)
    (hc : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (c i) x)
    (hfirst : ∀ i, ∀ x ∈ ball 0 1, ‖fderiv ℝ (c i) x‖ ≤ q)
    (hb : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (b i) (v (σ i) (c i x)))
    (he : ∀ i, EqOn (v i) (b i ∘ v (σ i) ∘ c i) (ball 0 1))
    (n k : ℕ) (i : I) {x : E} (hx : x ∈ ball 0 1)
    (ht : ∀ z ∈ closedBall 0 (q ^ n * ‖x‖), ContDiffAt ℝ k (v (σ^[n] i)) z) :
    ContDiffAt ℝ k (v i) x := by
  induction n generalizing i x with
  | zero =>
    refine ht x ?_
    rw [pow_zero, one_mul]
    exact mem_closedBall.mpr (dist_zero_right x).le
  | succ n ih =>
    have hd : ∀ y ∈ ball 0 1, DifferentiableAt ℝ (c i) y :=
      fun y hy => (hc i y hy).differentiableAt (by simp)
    have hnorm := (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le hd
      (hfirst i) (mem_ball_self zero_lt_one) hx
    rw [hfix i, sub_zero, sub_zero] at hnorm
    have hcx : c i x ∈ ball 0 1 := by
      rw [mem_ball, dist_zero_right] at hx ⊢
      exact hnorm.trans_lt ((mul_lt_of_lt_one_right hq hx).trans hq1)
    have hnext : ContDiffAt ℝ k (v (σ i)) (c i x) := by
      refine ih (i := σ i) (x := c i x) hcx ?_
      intro z hz
      rw [Function.iterate_succ_apply] at ht
      refine ht z (closedBall_subset_closedBall ?_ hz)
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hnorm (pow_nonneg hq.le n)
    have hinner := hnext.comp (f := c i) x (contDiffAt_infty.mp (hc i x hx) k)
    have houter := (contDiffAt_infty.mp (hb i x hx) k).comp
      (f := v (σ i) ∘ c i) x hinner
    refine houter.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact he i hy

/-- Smoothness of the germ at each periodic center propagates to the
entire open unit ball. The periods and the neighborhoods for finite
orders may both vary with the center. -/
theorem smooth_of_periodic_centers (hper : ∀ i, ∃ p : ℕ, 0 < p ∧ σ^[p] i = i)
    (hg : ∀ i, ContDiffAt ℝ ∞ (v i) 0) (hq : 0 < q) (hq1 : q < 1)
    (hfix : ∀ i, c i 0 = 0)
    (hc : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (c i) x)
    (hfirst : ∀ i, ∀ x ∈ ball 0 1, ‖fderiv ℝ (c i) x‖ ≤ q)
    (hb : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (b i) (v (σ i) (c i x)))
    (he : ∀ i, EqOn (v i) (b i ∘ v (σ i) ∘ c i) (ball 0 1)) :
    ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (v i) x := by
  intro i x hx
  obtain ⟨p, hp, hi⟩ := hper i
  refine contDiffAt_infty.mpr ?_
  intro k
  have hnear : {z | ContDiffAt ℝ k (v i) z} ∈ 𝓝 (0 : E) :=
    (contDiffAt_infty.mp (hg i) k).eventually (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
  have hsmall : q ^ (p * N) < r := hN _ (Nat.le_mul_of_pos_left N hp)
  refine contDiffAt_of_contracted_ball hq hq1 hfix hc hfirst hb he (p * N) k i hx ?_
  rw [Function.iterate_mul, Function.iterate_fixed hi]
  intro z hz
  rw [mem_ball, dist_zero_right] at hx
  have hrad : q ^ (p * N) * ‖x‖ < r :=
    (mul_lt_of_lt_one_right (pow_pos hq _) hx).trans hsmall
  exact hsub (closedBall_subset_ball hrad hz)

end SmoothDynamics.RankOne
