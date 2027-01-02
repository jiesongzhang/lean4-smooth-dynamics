/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.AxisInterpolation
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Interpolation in a varying frame

An invertible frame with both operator norms bounded by `M` sends
the cube of radius `r` into the ball of radius `M * r`. Its image
contains the ball of radius `r / M`. Rescaling to the unit cube
lets the interpolation constant depend only on degree and dimension.
-/

@[expose] public section

open Function Metric Polynomial
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Moving the center and rescaling a linear change of variables
preserve the bound on the degree along all lines. -/
theorem PatchPolynomial.in_frame {n : ℕ} {q : F → ℝ} (hq : PatchPolynomial n q)
    (A : E ≃L[ℝ] F) (x : E) (c : ℝ) :
    PatchPolynomial n (fun z : E ↦ q (c • A (z - x))) := by
  constructor
  · exact hq.smooth.comp (contDiff_const.smul (A.contDiff.comp
      (contDiff_id.sub contDiff_const)))
  · intro z v
    obtain ⟨p, hp, he⟩ := hq.line (c • A (z - x)) (c • A v)
    refine ⟨p, hp, fun t ↦ ?_⟩
    rw [add_sub_right_comm, map_add, map_smul, smul_add, smul_comm c t, he]

private theorem update_axis {d : ℕ} (t : Fin d → ℝ) (i : Fin d) (u : ℝ) :
    update t i u = update t i 0 + u • Pi.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i
  · simp [h]
  · simp [h]

/-- A common estimate by one-variable polynomials on the segments of
a frame gives a local approximating polynomial of degree at most `d * m`.
The frame may be chosen afresh at each center and each scale. -/
theorem exists_frame_bound (d m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : (Fin d → ℝ) ≃L[ℝ] E) (x : E) (M r ε : ℝ),
      1 ≤ M → ‖A.toContinuousLinearMap‖ ≤ M → ‖A.symm.toContinuousLinearMap‖ ≤ M →
      0 < r → 0 ≤ ε → ∀ f : E → ℝ,
      (∀ i : Fin d, ∀ y ∈ closedBall x (M * r), ∃ p : ℝ[X], p.natDegree ≤ m ∧
        ∀ u : ℝ, |u| ≤ r → |f (y + u • A (Pi.single i 1)) - p.eval u| ≤ ε) →
      ∃ q, PatchPolynomial (d * m) q ∧ ∀ z ∈ ball x ((1 / M) * r), |f z - q z| ≤ C * ε := by
  obtain ⟨K, hK, hint⟩ := exists_axis_bound d m
  refine ⟨K, hK, ?_⟩
  intro A x M r ε hM ha hb hr hε f hf
  have hM' := zero_lt_one.trans_le hM
  let g := fun t : Fin d → ℝ ↦ f (x + A (r • t))
  have hline (i : Fin d) (t : Fin d → ℝ) (ht : ‖t‖ ≤ 1) :
      ∃ p : ℝ[X], p.natDegree ≤ m ∧
        ∀ u : ℝ, |u| ≤ 1 → |g (update t i u) - p.eval u| ≤ ε := by
    let s := update t i 0
    have hs : ‖s‖ ≤ 1 := AxisInterpolation.update_unit ht i (by simp)
    have hsr : ‖r • s‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hs
    have hy : x + A (r • s) ∈ closedBall x (M * r) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (A.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul ha hsr (norm_nonneg _) hM'.le)
    obtain ⟨p, hp, he⟩ := hf i _ hy
    refine ⟨p.comp (C r * X), natDegree_comp_le.trans ?_, fun u hu ↦ ?_⟩
    · have hdeg : (C r * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
      simpa only [Nat.mul_one] using Nat.mul_le_mul hp hdeg
    · have hru : |r * u| ≤ r := by
        rw [abs_mul, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le hu
      dsimp only [g]
      rw [update_axis t i u, smul_add, smul_smul, map_add, map_smul A (r * u),
        ← add_assoc, eval_comp, eval_mul, eval_C, eval_X]
      exact he _ hru
  obtain ⟨q, hq, he⟩ := hint g ε hε hline
  refine ⟨_, hq.in_frame A.symm x r⁻¹, ?_⟩
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have ht : ‖r⁻¹ • A.symm (z - x)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have h := (A.symm.toContinuousLinearMap.le_opNorm (z - x)).trans
      (mul_le_mul hb hz.le (norm_nonneg _) hM'.le)
    refine le_trans (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)) ?_
    exact le_of_eq (by field_simp)
  have h := he _ ht
  dsimp only [g] at h
  rw [smul_inv_smul₀ hr.ne', A.apply_symm_apply, add_sub_cancel] at h
  exact h

end SmoothDynamics.RankOne
