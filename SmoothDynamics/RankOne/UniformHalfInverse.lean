/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformComposition
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import SmoothDynamics.RankOne.InverseBranch
import SmoothDynamics.RankOne.InverseBounds
import SmoothDynamics.RankOne.UniformChart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Choose

/-!
# Uniform local inversion at the identity

A common bound on second derivatives gives a common source ball for the
quantitative inverse theorem. On the target half-ball the inverse branches
inherit uniform bounds on all derivatives by the higher chain rule.
-/

@[expose] public section

open Metric Set
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth local inverses with both identities valid on uniform neighborhoods. -/
structure UniformLocalInverse (f g : ι → E → E) : Prop where
  smooth : UniformlySmooth g
  zero : ∀ i, g i 0 = 0
  left : UniformNear (fun i x ↦ g i (f i x) = x)
  right : UniformNear (fun i y ↦ f i (g i y) = y)

variable {f : ι → E → E} {r s K : ℝ}

/-- Two applications of the mean value theorem, first to the derivative,
then to the difference from the identity. -/
private theorem close_to_identity {g : E → E}
    (hd : ∀ x ∈ ball (0 : E) s, ContDiffAt ℝ ∞ g x)
    (h₂ : ∀ x ∈ ball (0 : E) s, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K)
    (hn : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ E)
    (hr : 0 < r) (hrs : r < s) (hK : 0 < K) (hsmall : K * r ≤ 1 / 2) :
    ApproximatesLinearOn g (ContinuousLinearMap.id ℝ E) (closedBall 0 r) (1 / 2) := by
  have hi : closedBall (0 : E) r ⊆ ball 0 s := closedBall_subset_ball hrs
  have hd' (x : E) (hx : x ∈ closedBall 0 r) :
      DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hd x (hi hx)).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hb (x : E) (hx : x ∈ closedBall 0 r) : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h₂ x (hi hx)
  intro x hx y hy
  refine (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz ↦ (hd z (hi hz)).differentiableAt (by simp)) ?_ hy hx
  intro z hz
  rw [← hn]
  have h := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
    hd' hb (mem_closedBall_self hr.le) hz
  rw [sub_zero] at h
  rw [mem_closedBall, dist_zero_right] at hz
  exact h.trans ((mul_le_mul_of_nonneg_left hz hK.le).trans hsmall)

omit [NormedSpace ℝ E] in
private theorem eq_of_lower {g : E → E}
    (hl : ∀ z ∈ closedBall 0 r, ∀ w ∈ closedBall 0 r, ‖z - w‖ ≤ 2 * ‖g z - g w‖)
    {x y : E} (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) (h : g x = g y) : x = y := by
  have hb := hl x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
  rw [h, sub_self, norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

/-- Uniform inversion when all the differentials at zero are the identity. -/
theorem UniformlySmooth.inverse_of_normalized [FiniteDimensional ℝ E]
    (hf : UniformlySmooth f) (hz : ∀ i, f i 0 = 0)
    (hn : ∀ i, fderiv ℝ (f i) 0 = ContinuousLinearMap.id ℝ E) :
    ∃ e, UniformLocalInverse f e := by
  let := FiniteDimensional.completeSpace ℝ E
  have hsmall := hf.small hz
  obtain ⟨s, hs, hd, hb⟩ := hf.bounds
  obtain ⟨K, hK, h₂⟩ := hb 2
  let r := min (s / 2) ((1 / 2) / K)
  have hr : 0 < r := lt_min (half_pos hs) (div_pos (half_pos zero_lt_one) hK)
  have hrs : r < s := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs)
  have hKr : K * r ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  have hc (i : ι) := inverse_on_half_ball (hz i) hr.le
    (close_to_identity (hd i) (h₂ i) (hn i) hr hrs hK hKr)
  have hi : ball (0 : E) r ⊆ ball 0 s := ball_subset_ball hrs.le
  choose e he heq de hl using fun i ↦
    exists_smooth_half_inverse hr (hz i) (fun x hx ↦ hd i x (hi hx)) (hc i).1 (hc i).2
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · have hb' : ∀ j : ℕ, 0 < j → ∃ C : ℝ, ∀ i, ∀ y ∈ ball (0 : E) (r / 2),
        ‖iteratedFDeriv ℝ j (f i) (e i y)‖ ≤ C := by
      intro j _
      obtain ⟨C, _, hC⟩ := hb j
      exact ⟨C, fun i _ hy ↦ hC i _ (hi (he i hy))⟩
    have hd' := uniform_inverse_derivative_bounds isOpen_ball de
      (fun i _ hy ↦ hd i _ (hi (he i hy))) heq hl hb'
    refine ⟨r / 2, half_pos hr, fun i y hy ↦ (de i y hy).contDiffWithinAt, fun k ↦ ?_⟩
    cases k with
    | zero =>
      refine ⟨r, hr, fun i y hy ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero]
      exact le_of_lt (by simpa only [mem_ball, dist_zero_right] using he i hy)
    | succ k =>
      obtain ⟨C, hC⟩ := hd' _ (Nat.succ_pos k)
      exact ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun i y hy ↦
        le_max_of_le_right (hC i y hy)⟩
  · intro i
    have h₀ : (0 : E) ∈ ball 0 (r / 2) := mem_ball_self (half_pos hr)
    exact eq_of_lower (hc i).2 (he i h₀) (mem_ball_self hr)
      ((heq i h₀).trans (hz i).symm)
  · have h : UniformNear (fun _ : ι ↦ fun x : E ↦ x ∈ ball 0 r) :=
      ⟨r, hr, fun _ _ hx ↦ hx⟩
    exact (h.and (hsmall _ (half_pos hr))).mono fun i _ hx ↦
      eq_of_lower (hc i).2 (he i hx.2) hx.1 (heq i hx.2)
  · exact ⟨r / 2, half_pos hr, fun i _ hy ↦ heq i hy⟩

end SmoothDynamics.RankOne
