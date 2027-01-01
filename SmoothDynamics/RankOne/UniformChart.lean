/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PeriodicRetraction
public import SmoothDynamics.RankOne.SecondOrder
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single inverse radius for a family of retractions

The derivative at zero may be an oblique projection. We first estimate
the difference between the chart and the identity by the difference
between the retraction and its linearization. We then apply a quantitative
inverse theorem with the identity as linear part. A bound on the first
two derivatives suffices.
-/

@[expose] public section

open Metric Set

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → E} {P : E →L[ℝ] E} {M K r : ℝ}

/-- On the smaller closed ball the Taylor remainder is Lipschitz with
constant proportional to the radius. -/
theorem remainder_lipschitz (h : DerivativeBoundsOn R (ball 0 1) M K)
    (hP : fderiv ℝ R 0 = P) (hr : r < 1)
    {x y : E} (hx : x ∈ closedBall 0 r) (hy : y ∈ closedBall 0 r) :
    ‖(R x - P x) - (R y - P y)‖ ≤ K * r * ‖x - y‖ := by
  have hi : closedBall (0 : E) r ⊆ ball 0 1 := closedBall_subset_ball hr
  let e : E → E := fun z ↦ R z - P z
  have hd (z : E) (hz : z ∈ closedBall 0 r) :
      HasFDerivAt e (fderiv ℝ R z - P) z :=
    (h.diff z (hi hz)).hasFDerivAt.sub P.hasFDerivAt
  have hb (z : E) (hz : z ∈ closedBall 0 r) : ‖fderiv ℝ e z‖ ≤ K * r := by
    rw [(hd z hz).fderiv, ← hP]
    have hv := h.variation 0 (mem_ball_self zero_lt_one) z (hi hz)
    rw [sub_zero] at hv
    rw [mem_closedBall, dist_zero_right] at hz
    exact hv.trans (mul_le_mul_of_nonneg_left hz h.second_nonneg)
  exact (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hd z hz).differentiableAt) hb hy hx

/-- The chart is a small Lipschitz perturbation of the identity. -/
theorem chart_close (h : DerivativeBoundsOn R (ball 0 1) M K)
    (hP : fderiv ℝ R 0 = P) (hp : ∀ z, P (P z) = P z) (hr : r < 1)
    (hsmall : (2 * M + 1) * K * r ≤ 1 / 2) :
    ApproximatesLinearOn (retractChart R P) (ContinuousLinearMap.id ℝ E)
      (closedBall 0 r) (1 / 2) := by
  intro x hx y hy
  let z := (R x - P x) - (R y - P y)
  have he : retractChart R P x - retractChart R P y - (x - y) = P z + P z - z := by
    simp only [retractChart, z, map_sub, hp]
    abel
  have hp' : ‖P‖ ≤ M := by
    rw [← hP]
    exact h.first 0 (mem_ball_self zero_lt_one)
  have hM : 0 ≤ M := h.first_nonneg
  have hz : ‖z‖ ≤ K * r * ‖x - y‖ := remainder_lipschitz h hP hr hx hy
  have hlin := P.le_of_opNorm_le hp' z
  change ‖retractChart R P x - retractChart R P y - (x - y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖
  rw [he]
  calc
    ‖P z + P z - z‖ ≤ ‖P z + P z‖ + ‖z‖ := norm_sub_le _ _
    _ ≤ (M * ‖z‖ + M * ‖z‖) + ‖z‖ :=
      add_le_add ((norm_add_le _ _).trans (add_le_add hlin hlin)) le_rfl
    _ = (2 * M + 1) * ‖z‖ := by ring
    _ ≤ (2 * M + 1) * (K * r * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ = (2 * M + 1) * K * r * ‖x - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

/-- A quantitative statement including the trivial normed space.
Every point of the target half-ball has a unique preimage in the
source ball and the inverse is 2-Lipschitz there. -/
theorem inverse_on_half_ball [CompleteSpace E] {g : E → E} (h0 : g 0 = 0) (hr : 0 ≤ r)
    (h : ApproximatesLinearOn g (ContinuousLinearMap.id ℝ E) (closedBall 0 r) (1 / 2)) :
    SurjOn g (closedBall 0 r) (closedBall 0 (r / 2)) ∧
      ∀ x ∈ closedBall 0 r, ∀ y ∈ closedBall 0 r, ‖x - y‖ ≤ 2 * ‖g x - g y‖ := by
  let L : (ContinuousLinearMap.id ℝ E).NonlinearRightInverse :=
    { toFun := id
      nnNorm := 1
      bound' := fun _ ↦ by simp
      right_inv' := fun _ ↦ rfl }
  constructor
  · have hs := h.surjOn_closedBall_of_nonlinearRightInverse L hr (b := 0) Subset.rfl
    change SurjOn g (closedBall 0 r) (closedBall (g 0) (((1 : ℝ)⁻¹ - 1 / 2) * r)) at hs
    rw [h0, inv_one, show (1 - 1 / 2 : ℝ) * r = r / 2 by ring] at hs
    exact hs
  intro x hx y hy
  have ha := h x hx y hy
  change ‖g x - g y - (x - y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ at ha
  have ht := norm_sub_le (g x - g y) (g x - g y - (x - y))
  rw [sub_sub_cancel] at ht
  linarith only [ht, ha]

/-- Choose the radius before choosing a center. -/
theorem exists_inverse_radius (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (2 * M + 1) * K * r ≤ 1 / 2 := by
  let D := (2 * M + 1) * K
  have hD : 0 ≤ D := mul_nonneg (by positivity) hK
  have hp : 0 < D + 1 := add_pos_of_nonneg_of_pos hD zero_lt_one
  obtain ⟨r, hr, h⟩ := exists_between
    (show 0 < min 1 ((1 / 2) / (D + 1)) from lt_min zero_lt_one (by positivity))
  have hb := (lt_div_iff₀ hp).mp (lt_min_iff.mp h).2
  refine ⟨r, hr, (lt_min_iff.mp h).1, ?_⟩
  calc
    D * r = r * D := mul_comm _ _
    _ ≤ r * (D + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le
    _ ≤ _ := hb.le

variable {X : Type*} [MetricSpace X] [CompleteSpace E] {d : Set X}
    {C : ℕ → ℝ} {v : X → E → E}

/-- Uniform injectivity and coverage for the actual straightening
formula. The Lipschitz estimate is simultaneous at all centers. -/
theorem DensePlaques.uniform_inverse (P : DensePlaques v d (ball 0 1) C)
    (hfix : ∀ x ∈ d, v x 0 = 0)
    (hid : ∀ x ∈ d, ∀ z ∈ ball 0 1, v x (v x z) = v x z) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x : X,
      let g := retractChart (v x) (fderiv ℝ (v x) 0)
      SurjOn g (closedBall 0 r) (closedBall 0 (r / 2)) ∧
        ∀ z ∈ closedBall 0 r, ∀ w ∈ closedBall 0 r, ‖z - w‖ ≤ 2 * ‖g z - g w‖ := by
  obtain ⟨r, hr, h₁, hsmall⟩ := exists_inverse_radius (abs_nonneg (C 1)) (abs_nonneg (C 2))
  refine ⟨r, hr, h₁, fun x ↦ ?_⟩
  have hs := P.smooth_with_bounds x
  have hd : DerivativeBoundsOn (v x) (ball 0 1) |C 1| |C 2| := by
    apply DerivativeBoundsOn.of_second_derivative (convex_ball _ _)
      (abs_nonneg _) (abs_nonneg _)
    · exact fun z hz ↦ (hs z hz).1.differentiableAt (by simp)
    · exact fun z hz ↦ ((hs z hz).1.fderiv_right (m := 1) (by simp)).differentiableAt_one
    · intro z hz
      rw [← norm_iteratedFDeriv_one]
      exact ((hs z hz).2 1 zero_lt_one).trans (le_abs_self _)
    · intro z hz
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact ((hs z hz).2 2 (by decide)).trans (le_abs_self _)
  have hz : (0 : E) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨h0, hp⟩ := (P.tangent_projections hz hfix hid).2 x
  have hchart := chart_close (P := fderiv ℝ (v x) 0) hd rfl
    (fun z ↦ DFunLike.congr_fun hp z) h₁ hsmall
  exact inverse_on_half_ball (g := retractChart (v x) (fderiv ℝ (v x) 0))
    (by simp [retractChart, h0]) hr.le hchart

end SmoothDynamics.RankOne
