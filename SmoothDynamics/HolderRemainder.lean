/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.ConeRates
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Hölder remainders in moving coordinates

The reference derivative can be taken at a point outside the segment
joining the two orbits. The second estimate applies a moving linear chart
to the error and supplies the perturbation bound in `ConeRates.exists_tube`.
-/

@[expose] public section

open Real Metric

namespace SmoothDynamics.ConeRates

variable {E G Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → G} {φ : E →L[ℝ] G} {p x y : E} {C α D V : ℝ}

/-- Mean value estimate relative to a reference derivative `φ`.
Only differentiability along the joining segment is required. -/
theorem holder_remainder (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hf : ∀ u ∈ segment ℝ x y, DifferentiableAt ℝ f u)
    (hh : ∀ u ∈ segment ℝ x y, ‖fderiv ℝ f u - φ‖ ≤ C * dist u p ^ α)
    (hx : dist x p ≤ D) (hy : ‖y - x‖ ≤ V) :
    ‖f y - f x - φ (y - x)‖ ≤ C * (D + V) ^ α * ‖y - x‖ := by
  have hv := (norm_nonneg _).trans hy
  have hseg : segment ℝ x y ⊆ closedBall p (D + V) := by
    apply (convex_closedBall p (D + V)).segment_subset
    · exact mem_closedBall.mpr (hx.trans (le_add_of_nonneg_right hv))
    · rw [mem_closedBall, add_comm]
      exact (dist_triangle y x p).trans (add_le_add (by rwa [dist_eq_norm]) hx)
  refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' hf ?_
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  intro u hu
  exact (hh u hu).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow dist_nonneg (mem_closedBall.mp (hseg hu)) hα) hC)

/-- The rescaling at time `n+1` costs one extra factor `exp (η+σ)`.
Taking `z'` and `zlin` to be the nonlinear and block-linear images in
the shifted chart gives precisely the error input to `exists_tube`. -/
theorem shifted_remainder {K η σ : ℝ} {z z' zlin : Z}
    (n : ℕ) (T : G →L[ℝ] Z) (hK : 0 ≤ K) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hf : ∀ u ∈ segment ℝ x y, DifferentiableAt ℝ f u)
    (hh : ∀ u ∈ segment ℝ x y, ‖fderiv ℝ f u - φ‖ ≤ C * dist u p ^ α)
    (hx : dist x p ≤ D) (hy : ‖y - x‖ ≤ V)
    (hT : ‖T‖ ≤ K * exp ((η + σ) * ((n : ℝ) + 1)))
    (hz : exp (σ * n) * ‖y - x‖ ≤ ‖z‖)
    (hz' : T (f y - f x) = z') (hlin : T (φ (y - x)) = zlin) :
    ‖z' - zlin‖ ≤ K * C * exp (η + σ) * exp (η * n) * (D + V) ^ α * ‖z‖ := by
  have hD := dist_nonneg.trans hx
  have hV := (norm_nonneg _).trans hy
  rw [← hz', ← hlin, ← map_sub]
  refine (T.le_of_opNorm_le hT _).trans ?_
  refine (mul_le_mul_of_nonneg_left (holder_remainder hC hα hf hh hx hy)
    (mul_nonneg hK (exp_pos _).le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [mul_add, mul_one, add_mul, exp_add, exp_add]
  exact le_of_eq (by ring)

end SmoothDynamics.ConeRates
