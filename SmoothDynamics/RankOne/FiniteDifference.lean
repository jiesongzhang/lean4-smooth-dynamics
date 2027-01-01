/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Interpolation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation by finite differences

A single step of size `h` costs one derivative. To bound the derivative of
order `n + 1`, apply the estimate of order `n` to `z ↦ f (z + u) - f z`
for `‖u‖ = h`. The mean value inequality controls the top derivative of
this difference and the error in replacing the difference by a derivative.
The estimate holds on any real normed space. The directions in successive
differences need not agree.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {h K δ : ℝ}

private theorem iterated_increment {n : ℕ} {R : ℝ}
    (hf : ∀ y ∈ closedBall x R, ContDiffAt ℝ ∞ f y)
    (hK : ∀ y ∈ closedBall x R, ‖iteratedFDeriv ℝ (n + 1) f y‖ ≤ K)
    {y z : E} (hy : y ∈ closedBall x R) (hz : z ∈ closedBall x R) :
    ‖iteratedFDeriv ℝ n f z - iteratedFDeriv ℝ n f y‖ ≤ K * ‖z - y‖ := by
  refine (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ hy hz
  · exact fun w hw => (hf w hw).differentiableAt_iteratedFDeriv
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
  · intro w hw
    rw [norm_fderiv_iteratedFDeriv]
    exact hK w hw

private theorem iterated_step {n : ℕ} (hh : 0 < h) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hf : ∀ y ∈ closedBall x h, ContDiffAt ℝ ∞ f y)
    (htop : ∀ y ∈ closedBall x h, ‖iteratedFDeriv ℝ (n + 2) f y‖ ≤ K)
    (hosc : ∀ y, ‖y - x‖ = h →
      ‖iteratedFDeriv ℝ n f y - iteratedFDeriv ℝ n f x‖ ≤ δ) :
    ‖iteratedFDeriv ℝ (n + 1) f x‖ * h ≤ δ + K * h * h := by
  rw [← norm_fderiv_iteratedFDeriv, ← le_div_iff₀ hh]
  refine fderiv_bound_of_variation hh hK hδ
    (fun z hz => (hf z hz).differentiableAt_iteratedFDeriv
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)) ?_ hosc
  intro z hz
  rw [← dist_eq_norm, fderiv_iteratedFDeriv, Function.comp_apply, Function.comp_apply]
  refine ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).isometry.dist_eq
    (iteratedFDeriv ℝ (n + 1) f z) (iteratedFDeriv ℝ (n + 1) f x)).trans_le ?_
  rw [dist_eq_norm]
  have hd : ‖z - x‖ ≤ h := by simpa only [mem_closedBall, dist_eq_norm] using hz
  exact (iterated_increment (n := n + 1) hf htop (mem_closedBall_self hh.le) hz).trans
    (mul_le_mul_of_nonneg_left hd hK)

/-- At scale `h`, an increment bound `δ` and one more derivative bounded
by `K` imply `‖Dʲ f(x)‖ ≤ 2^(j-1) δ / h^j + j K h`, where `j = n + 1`.
Only increments whose length is exactly `h` enter the hypothesis. -/
theorem finite_difference_bound (n : ℕ) (hh : 0 < h) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hf : ∀ y ∈ closedBall x (((n : ℝ) + 1) * h), ContDiffAt ℝ ∞ f y)
    (htop : ∀ y ∈ closedBall x (((n : ℝ) + 1) * h), ‖iteratedFDeriv ℝ (n + 2) f y‖ ≤ K)
    (hosc : ∀ y ∈ closedBall x (((n : ℝ) + 1) * h),
      ∀ z ∈ closedBall x (((n : ℝ) + 1) * h), ‖z - y‖ = h → ‖f z - f y‖ ≤ δ) :
    ‖iteratedFDeriv ℝ (n + 1) f x‖ * h ^ (n + 1) ≤
      2 ^ n * δ + ((n : ℝ) + 1) * K * h ^ (n + 2) := by
  induction n generalizing f K δ with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, pow_one] at hf htop hosc ⊢
    rw [show K * h ^ 2 = K * h * h by ring]
    refine iterated_step (n := 0) hh hK hδ hf htop ?_
    intro y hy
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]
    exact hosc x (mem_closedBall_self hh.le) y (by rw [mem_closedBall, dist_eq_norm, hy]) hy
  | succ n ih =>
    let R := ((n : ℝ) + 1) * h
    let S := (((n + 1 : ℕ) : ℝ) + 1) * h
    have hR : 0 ≤ R := by unfold R; positivity
    have hS : S = R + h := by
      dsimp only [R, S]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have hsub : closedBall x R ⊆ closedBall x S :=
      closedBall_subset_closedBall (by rw [hS]; exact le_add_of_nonneg_right hh.le)
    have hsub' : closedBall x h ⊆ closedBall x S :=
      closedBall_subset_closedBall (by rw [hS]; exact le_add_of_nonneg_left hR)
    let D := (2 ^ n * (2 * δ) + ((n : ℝ) + 1) * (K * h) * h ^ (n + 2)) / h ^ (n + 1)
    have hD : 0 ≤ D := by unfold D; positivity
    have hdiff : ∀ y, ‖y - x‖ = h →
        ‖iteratedFDeriv ℝ (n + 1) f y - iteratedFDeriv ℝ (n + 1) f x‖ ≤ D := by
      intro y hy
      let u := y - x
      have hu : ‖u‖ = h := hy
      have hshift : ∀ z ∈ closedBall x R, z + u ∈ closedBall x S := by
        intro z hz
        rw [mem_closedBall, dist_eq_norm] at hz ⊢
        rw [hS, add_sub_right_comm]
        exact (norm_add_le _ _).trans (add_le_add hz hu.le)
      let g := (fun z => f (z + u)) - f
      have htrans : ∀ z ∈ closedBall x R, ContDiffAt ℝ ∞ (fun w => f (w + u)) z :=
        fun z hz => (hf _ (hshift z hz)).comp (f := fun w => w + u) z
          (contDiffAt_id.add contDiffAt_const)
      have hg : ∀ z ∈ closedBall x R, ContDiffAt ℝ ∞ g z :=
        fun z hz => (htrans z hz).sub (hf _ (hsub hz))
      have hid : ∀ z ∈ closedBall x R, ∀ j : ℕ, iteratedFDeriv ℝ j g z =
          iteratedFDeriv ℝ j f (z + u) - iteratedFDeriv ℝ j f z := by
        intro z hz j
        dsimp only [g]
        rw [iteratedFDeriv_sub_apply (i := j) ((htrans z hz).of_le (by simp))
          ((hf z (hsub hz)).of_le (by simp)), iteratedFDeriv_comp_add_right]
      have htop' : ∀ z ∈ closedBall x R, ‖iteratedFDeriv ℝ (n + 2) g z‖ ≤ K * h := by
        intro z hz
        rw [hid z hz]
        have hi := iterated_increment (n := n + 2) hf htop (hsub hz) (hshift z hz)
        rw [add_sub_cancel_left, hu] at hi
        exact hi
      have hosc' : ∀ z ∈ closedBall x R, ∀ w ∈ closedBall x R,
          ‖w - z‖ = h → ‖g w - g z‖ ≤ 2 * δ := by
        intro z hz w hw _
        have hinc : ∀ t ∈ closedBall x R, ‖g t‖ ≤ δ := by
          intro t ht
          exact hosc t (hsub ht) _ (hshift t ht) (by rw [add_sub_cancel_left, hu])
        rw [two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hinc w hw) (hinc z hz))
      have hbound := ih (f := g) (K := K * h) (δ := 2 * δ)
        (mul_nonneg hK hh.le) (by positivity) hg htop' hosc'
      rw [hid x (mem_closedBall_self hR), show x + u = y by
        dsimp only [u]
        rw [add_comm, sub_add_cancel]] at hbound
      exact (le_div_iff₀ (pow_pos hh (n + 1))).mpr hbound
    have hstep := iterated_step (n := n + 1) hh hK hD (fun z hz => hf z (hsub' hz))
      (fun z hz => htop z (hsub' hz)) hdiff
    calc
      _ = ‖iteratedFDeriv ℝ (n + 1 + 1) f x‖ * h * h ^ (n + 1) := by
        rw [pow_succ', ← mul_assoc]
      _ ≤ (D + K * h * h) * h ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hstep (pow_nonneg hh.le _)
      _ = _ := by
        dsimp only [D]
        rw [add_mul, div_mul_cancel₀ _ (pow_pos hh _).ne', Nat.cast_succ]
        ring

end SmoothDynamics.RankOne
