/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformChart
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith

/-!
# Smooth inverse branches on the common target ball

A lower Lipschitz estimate survives differentiation in each direction.
In finite dimensions this gives a local diffeomorphism throughout the
open source ball. The chosen preimage of a point of the target half-ball
is interior. Uniqueness on the closed ball then identifies the chosen
function with the smooth local inverse.
-/

@[expose] public section

open Filter Metric Function Set
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} {r : ℝ}

/-- A uniform lower bound for the differential throughout the open ball. -/
theorem lower_derivative_on_ball
    (hl : ∀ z ∈ closedBall 0 r, ∀ w ∈ closedBall 0 r, ‖z - w‖ ≤ 2 * ‖f z - f w‖)
    {x : E} (hx : x ∈ ball 0 r) (hd : DifferentiableAt ℝ f x) (v : E) :
    ‖v‖ ≤ 2 * ‖fderiv ℝ f x v‖ := by
  have hline : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    have h : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 (x + (0 : ℝ) • v)) :=
      (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous fun t : ℝ ↦ x + t • v).tendsto 0
    rw [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hi := ((hasFDerivAt_id x (𝕜 := ℝ)).hasLineDerivAt v).tendsto_slope_zero.norm
  have hf := (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm
  refine le_of_tendsto_of_tendsto hi (hf.const_mul 2) ?_
  filter_upwards [hline (isOpen_ball.mem_nhds hx)] with t ht
  have he := hl _ (ball_subset_closedBall ht) x (ball_subset_closedBall hx)
  change ‖t⁻¹ • (x + t • v - x)‖ ≤ 2 * ‖t⁻¹ • (f (x + t • v) - f x)‖
  rw [norm_smul, norm_smul, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

variable [FiniteDimensional ℝ E]

/-- Local uniqueness is enough. No differentiability or continuity
hypothesis on the choice of preimages is needed. -/
theorem smooth_selected_inverse [CompleteSpace E]
    (hl : ∀ z ∈ closedBall 0 r, ∀ w ∈ closedBall 0 r, ‖z - w‖ ≤ 2 * ‖f z - f w‖)
    (hg : MapsTo g (ball 0 (r / 2)) (ball 0 r))
    (he : ∀ y ∈ ball 0 (r / 2), f (g y) = y)
    {y : E} (hy : y ∈ ball 0 (r / 2)) (hs : ContDiffAt ℝ ∞ f (g y)) :
    ContDiffAt ℝ ∞ g y := by
  have hd := hs.differentiableAt (by simp)
  let L := (fderiv ℝ f (g y)).toLinearMap
  have hi : Injective L := by
    intro a b h
    have hz : fderiv ℝ f (g y) (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    have hn := lower_derivative_on_ball hl (hg hy) hd (a - b)
    rw [hz, norm_zero, mul_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  let A := (LinearEquiv.ofBijective L
    ⟨hi, LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have ha : HasFDerivAt f (A : E →L[ℝ] E) (g y) := hd.hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hs.toOpenPartialHomeomorph f ha hn
  have ht : y ∈ e.target := by
    have h := hs.image_mem_toOpenPartialHomeomorph_target ha hn
    rw [he y hy] at h
    exact h
  have hi' : ContDiffAt ℝ ∞ e.symm y := by
    have h := hs.to_localInverse ha hn
    rw [he y hy] at h
    exact h
  have hz : e.symm y = g y := by
    have h := hs.localInverse_apply_image ha hn
    rw [he y hy] at h
    exact h
  have hb : ∀ᶠ z in 𝓝 y, e.symm z ∈ ball 0 r :=
    hi'.continuousAt.preimage_mem_nhds (by rw [hz]; exact isOpen_ball.mem_nhds (hg hy))
  refine hi'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hy, e.open_target.mem_nhds ht, hb] with z hm hz' hq
  have ha' := hl _ (ball_subset_closedBall (hg hm)) _ (ball_subset_closedBall hq)
  have he' : f (e.symm z) = z := e.right_inv hz'
  rw [he z hm, he', sub_self, norm_zero, mul_zero] at ha'
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ha' (norm_nonneg _)))

/-- Inverting on the target half-ball. The formula outside the ball
is arbitrary and is never differentiated. -/
theorem exists_smooth_half_inverse [CompleteSpace E] (hr : 0 < r) (h₀ : f 0 = 0)
    (hf : ∀ x ∈ ball 0 r, ContDiffAt ℝ ∞ f x)
    (ho : SurjOn f (closedBall 0 r) (closedBall 0 (r / 2)))
    (hl : ∀ z ∈ closedBall 0 r, ∀ w ∈ closedBall 0 r, ‖z - w‖ ≤ 2 * ‖f z - f w‖) :
    ∃ e : E → E, MapsTo e (ball 0 (r / 2)) (ball 0 r) ∧
      EqOn (f ∘ e) id (ball 0 (r / 2)) ∧
      (∀ y ∈ ball 0 (r / 2), ContDiffAt ℝ ∞ e y) ∧
      ∀ y ∈ ball 0 (r / 2), ∀ v, ‖v‖ ≤ 2 * ‖fderiv ℝ f (e y) v‖ := by
  classical
  have hex (y : E) (hy : y ∈ ball 0 (r / 2)) : ∃ z ∈ ball 0 r, f z = y := by
    obtain ⟨z, hz, he⟩ := ho (ball_subset_closedBall hy)
    have hh := hl z hz 0 (mem_closedBall_self hr.le)
    rw [sub_zero, h₀, he, sub_zero] at hh
    rw [mem_ball, dist_zero_right] at hy
    exact ⟨z, by rw [mem_ball, dist_zero_right]; linarith only [hy, hh], he⟩
  let e := fun y ↦ if h : y ∈ ball 0 (r / 2) then (hex y h).choose else (0 : E)
  have hs (y : E) (hy : y ∈ ball 0 (r / 2)) : e y ∈ ball 0 r ∧ f (e y) = y := by
    dsimp only [e]
    rw [dite_eq_left hy]
    exact (hex y hy).choose_spec
  have hm : MapsTo e (ball 0 (r / 2)) (ball 0 r) := fun y hy ↦ (hs y hy).1
  have he : ∀ y ∈ ball 0 (r / 2), f (e y) = y := fun y hy ↦ (hs y hy).2
  refine ⟨e, hm, fun y hy ↦ he y hy, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact smooth_selected_inverse hl hm he hy (hf _ (hm hy))
  · exact lower_derivative_on_ball hl (hm hy) ((hf _ (hm hy)).differentiableAt (by simp))

end SmoothDynamics.RankOne
