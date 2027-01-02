/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseJordanVectors
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial growth from generalized eigenfunctionals

Use complex-valued real-linear coordinates on the real model. A single
real projection can use many different characters, including conjugate
pairs and nontrivial Jordan chains. No power estimates are assumed.
-/

@[expose] public section

open Multiplicative Set

namespace SmoothDynamics.RankOne.Coarse

variable {k N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)}
    {W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ)} {L : LinearFlag Z N}

/-- Precomposition is a representation since the lattice is commutative.
It is complex-linear on complex-valued real-linear functionals. -/
noncomputable def jordanPullback (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)) :
    Multiplicative (Fin k → ℤ) →* ((Z →L[ℝ] ℂ) →L[ℂ] (Z →L[ℝ] ℂ)) where
  toFun g :=
    let P : (Z →L[ℝ] ℂ) →ₗ[ℂ] (Z →L[ℝ] ℂ) :=
      { toFun := fun u ↦ u.comp (A g).toContinuousLinearMap
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
    P.mkContinuous ‖(A g).toContinuousLinearMap‖ fun u ↦
      (u.opNorm_comp_le (A g).toContinuousLinearMap).trans_eq (mul_comm _ _)
  map_one' := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun z ↦ ?_
    exact congrArg u (congrArg (fun T : Z ≃L[ℝ] Z ↦ T z) (map_one A))
  map_mul' := by
    intro g h
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun z ↦ ?_
    have he : A (g * h) = A h * A g := by rw [mul_comm, map_mul]
    exact congrArg u (congrArg (fun T : Z ≃L[ℝ] Z ↦ T z) he)

theorem jordanPullback_apply (g : Multiplicative (Fin k → ℤ)) (u : Z →L[ℝ] ℂ) (z : Z) :
    jordanPullback A g u z = u (A g z) := rfl

/-- A finite presentation of each real projection by joint generalized
eigenfunctionals. The coordinate maps need not be independent. -/
structure JordanCoordinates (L : LinearFlag Z N)
    (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z))
    (W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ)) : Prop where
  finite : ∀ i, (W i).Finite
  nonempty : ∀ i, (W i).Nonempty
  rows : ∀ i : Fin N, ∃ (r : ℕ) (φ : Fin r → (Fin k → ℝ) →L[ℝ] ℝ)
    (u : Fin r → Z →L[ℝ] ℂ) (F : Fin r → ℂ →L[ℝ] Z),
    (∀ j, φ j ∈ W i) ∧ (∀ j, IsJordanWeight (jordanPullback A) (φ j) (u j)) ∧
    ∀ z, L.P i.val z = ∑ j, F j (u j z)

private theorem JordanCoordinates.block (h : JordanCoordinates L A W) (i : Fin N) :
    ∃ (B : ℝ) (e : ℕ), 0 ≤ B ∧ ∀ (m : Fin k → ℤ) (t : ℝ),
      (∀ ψ ∈ W i, ψ (latticePoint m) ≤ t) → ∀ z : Z,
        ‖L.P i.val (A (ofAdd m) z)‖ ≤ B * (1 + ‖latticePoint m‖) ^ e * Real.exp t * ‖z‖ := by
  obtain ⟨r, φ, u, F, hφ, hu, hf⟩ := h.rows i
  choose C d hC hc using fun j ↦ (hu j).bound
  obtain ⟨e, he⟩ := (finite_range d).bddAbove
  refine ⟨∑ j, ‖F j‖ * C j, e, Finset.sum_nonneg (fun j _ ↦
    mul_nonneg (norm_nonneg _) (hC j)), fun m t ht z ↦ ?_⟩
  rw [hf]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hs : 1 ≤ 1 + ‖latticePoint m‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hrow : ‖jordanPullback A (ofAdd m) (u j)‖ ≤
      C j * (1 + ‖latticePoint m‖) ^ e * Real.exp t := by
    exact (hc j m).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (he (mem_range_self j))) (hC j))
      (Real.exp_le_exp.mpr (ht _ (hφ j))) (Real.exp_pos _).le
      (mul_nonneg (hC j) (by positivity)))
  have hv := ((jordanPullback A (ofAdd m) (u j)).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hrow (norm_nonneg z))
  rw [jordanPullback_apply] at hv
  refine ((F j).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans ?_)
  exact le_of_eq (by ring)

/-- The common polynomial and the maximizing weight in the lattice
estimate follow from the generator equations on a finite family of rows. -/
theorem WeightBound.of_jordan (hp : ∀ m, L.Preserved (A (ofAdd m)))
    (h : JordanCoordinates L A W) : WeightBound L A W := by
  classical
  choose C d _hC hc using h.block
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  obtain ⟨e, he⟩ := (finite_range d).bddAbove
  refine ⟨h.finite, |B|, e, abs_nonneg _, fun m i ↦ ?_⟩
  obtain ⟨φ, hφ, hmax⟩ := (h.finite i).toFinset.exists_max_image
    (fun ψ ↦ ψ (latticePoint m)) ((h.finite i).toFinset_nonempty.mpr (h.nonempty i))
  refine ⟨φ, (h.finite i).mem_toFinset.mp hφ, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖A (ofAdd m) (L.P i.val z)‖ ≤ _
  rw [hp m i i.isLt]
  refine (hc i m _ (fun ψ hψ ↦ hmax ψ ((h.finite i).mem_toFinset.mpr hψ)) z).trans ?_
  have hs : 1 ≤ 1 + ‖latticePoint m‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul ((hB (mem_range_self i)).trans (le_abs_self _))
      (pow_le_pow_right₀ hs (he (mem_range_self i))) (by positivity) (abs_nonneg _))
    (Real.exp_pos _).le) (norm_nonneg _)

end SmoothDynamics.RankOne.Coarse
