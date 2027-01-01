/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PolynomialCurves
public import SmoothDynamics.RankOne.Fitting
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Interpolation on return times

For the moving cosets in §5 the values on each mesh have the form
`R^j aₙ(j)` with a uniform degree bound for the polynomial `aₙ`. Their
limits at real times lie in the generalized one-space. Projection onto
this space converts the twisted recurrence to an ordinary difference
equation of bounded order, so the mesh limit is polynomial.
-/

@[expose] public section

open Filter Function
open scoped Topology fwdDiff

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The forward shift minus the return operator. -/
def twistedDiff (R : Module.End ℝ E) (u : ℤ → E) (j : ℤ) : E :=
  u (j + 1) - R (u j)

/-- Each difference removes one degree from the polynomial factor. -/
theorem twistedDiff_iter (R : E ≃ₗ[ℝ] E) (a : ℤ → E) (k : ℕ) (j : ℤ) :
    (twistedDiff R.toLinearMap)^[k] (fun i ↦ (R ^ i) (a i)) j =
      (R ^ (j + (k : ℤ))) (Δ_[(1 : ℤ)]^[k] a j) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', twistedDiff, ih, ih, iterate_succ_apply', fwdDiff,
      Nat.cast_succ, map_sub, show j + 1 + k = j + ((k : ℤ) + 1) by ring]
    congr 1
    rw [show j + ((k : ℤ) + 1) = 1 + (j + (k : ℤ)) by ring,
      zpow_add R 1 _, zpow_one]
    rfl

/-- The moving return data satisfy a common recurrence. -/
theorem twistedDiff_polynomial (R : E ≃ₗ[ℝ] E) {a : ℝ → E} {d : ℕ}
    (ha : PolynomialCurve d a) :
    (twistedDiff R.toLinearMap)^[d + 1] (fun j ↦ (R ^ j) (a (j : ℝ))) = 0 := by
  funext j
  rw [twistedDiff_iter R (fun i : ℤ ↦ a (i : ℝ)), PolynomialCurve.diff_int,
    ha.diff_zero, Pi.zero_apply, map_zero]
  rfl

/-- For a functional killing the image of `(R-1)^k`, each ordinary
difference reduces either the twist order or the exponent `k`. -/
theorem projected_difference (R : Module.End ℝ E) {d k : ℕ} {u : ℤ → E}
    (hu : (twistedDiff R)^[d] u = 0) (P : Module.Dual ℝ E)
    (hP : ∀ x, P (((R - 1) ^ k) x) = 0) :
    Δ_[(1 : ℤ)]^[d + k] (P ∘ u) = 0 := by
  induction d generalizing k P u with
  | zero =>
    have h : u = 0 := hu
    funext j
    simp [h, fwdDiff_iter_eq_sum_shift]
  | succ d ih =>
    induction k generalizing P with
    | zero =>
      have h : P ∘ u = 0 := by
        funext i
        change P (u i) = 0
        simpa only [pow_zero, one_apply_eq_self] using hP (u i)
      funext j
      rw [h, fwdDiff_iter_eq_sum_shift]
      simp
    | succ k ihk =>
      let L := P.comp (R - 1)
      have hl : ∀ x, L (((R - 1) ^ k) x) = 0 := by
        intro x
        rw [pow_succ'] at hP
        exact hP x
      have hs : Δ_[(1 : ℤ)] (P ∘ u) = P ∘ twistedDiff R u + L ∘ u := by
        funext j
        simp only [fwdDiff, comp_apply, twistedDiff, L, LinearMap.comp_apply,
          LinearMap.sub_apply, one_apply_eq_self, map_sub, Pi.add_apply, sub_add_sub_cancel]
      rw [iterate_succ_apply] at hu
      rw [Nat.add_succ, iterate_succ_apply, hs, fwdDiff_iter_add, ihk L hl, add_zero,
        show d + 1 + k = d + (k + 1) by omega]
      exact ih hu P hP

variable [FiniteDimensional ℝ E] {d : ℕ} {u : ℕ → ℤ → E} {w : ℝ → E}

/-- Convergence along all return indices approaching a real parameter. -/
def ReturnMeshLimit (u : ℕ → ℤ → E) (w : ℝ → E) : Prop :=
  ∀ (j : ℕ → ℤ) (t : ℝ), Tendsto (fun n ↦ returnMesh n (j n)) atTop (𝓝 t) →
    Tendsto (fun n ↦ u n (j n)) atTop (𝓝 (w t))

/-- One application of the shifted recurrence corresponds to `1 - R`
in the mesh limit. -/
theorem ReturnMeshLimit.twisted (h : ReturnMeshLimit u w) (R : Module.End ℝ E) :
    ReturnMeshLimit (fun n ↦ twistedDiff R (u n)) (fun t ↦ w t - R (w t)) := by
  intro j t hj
  have hs : Tendsto (fun n ↦ returnMesh n (j n + 1)) atTop (𝓝 t) := by
    simpa only [returnMesh, Int.cast_add, Int.cast_one, add_div, add_zero] using
      hj.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact (h _ _ hs).sub ((R.continuous_of_finiteDimensional.tendsto _).comp (h _ _ hj))

/-- The limiting values belong to the generalized one-space with an
exponent controlled by the order of the recurrence. -/
theorem ReturnMeshLimit.annihilated (h : ReturnMeshLimit u w) (R : Module.End ℝ E)
    (hu : ∀ n, (twistedDiff R)^[d] (u n) = 0) (t : ℝ) : ((R - 1) ^ d) (w t) = 0 := by
  induction d generalizing u w with
  | zero =>
    obtain ⟨j, hj⟩ := exists_return_index t
    rw [pow_zero, one_apply_eq_self]
    apply tendsto_nhds_unique (h j t hj)
    have hz (n : ℕ) : u n = 0 := hu n
    simp only [hz, Pi.zero_apply]
    exact tendsto_const_nhds
  | succ d ih =>
    have hz (n : ℕ) : (twistedDiff R)^[d] (twistedDiff R (u n)) = 0 := by
      rw [← iterate_succ_apply]
      exact hu n
    have hh := ih (h.twisted R) hz
    rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      ← neg_sub (w t) (R (w t)), map_neg, hh, neg_zero]

/-- Project the recurrence along the Fitting image and interpolate the
resulting ordinary polynomial sequences at fixed real nodes. -/
theorem ReturnMeshLimit.polynomial (h : ReturnMeshLimit u w) (R : Module.End ℝ E)
    (hu : ∀ n, (twistedDiff R)^[d + 1] (u n) = 0) :
    PolynomialCurve (d + Module.finrank ℝ E) w := by
  let P := (fittingKernel R).projection (fittingImage R) (fitting_isCompl R).symm
  have hP (x : E) : P (((R - 1) ^ Module.finrank ℝ E) x) = 0 :=
    Submodule.projection_apply_of_mem_right (fitting_isCompl R).symm ⟨x, rfl⟩
  have hw (t : ℝ) : P (w t) = w t := by
    apply Submodule.projection_apply_of_mem_left
    apply Module.End.ker_pow_le_ker_pow_finrank (R - 1) (d + 1)
    exact h.annihilated R hu t
  intro ℓ
  let L := ℓ.comp P
  have hl (x : E) : L (((R - 1) ^ Module.finrank ℝ E) x) = 0 := by
    rw [show L = ℓ.comp P from rfl, LinearMap.comp_apply, hP, map_zero]
  refine polynomial_of_return_mesh (v := fun n ↦ L ∘ u n) ?_ ?_
  · intro n
    rw [show d + Module.finrank ℝ E + 1 = d + 1 + Module.finrank ℝ E by omega]
    exact projected_difference R (hu n) L hl
  · intro j t hj
    have he : L (w t) = ℓ (w t) := congrArg ℓ (hw t)
    rw [← he]
    exact (L.continuous_of_finiteDimensional.tendsto _).comp (h j t hj)

/-- The interpolation step of the polynomial extension lemma. Each
polynomial factor may vary with the mesh, subject only to a degree bound. -/
theorem polynomial_of_twisted_returns (R : E ≃ₗ[ℝ] E) (a : ℕ → ℝ → E)
    (ha : ∀ n, PolynomialCurve d (a n))
    (h : ReturnMeshLimit (fun n j ↦ (R ^ j) (a n (j : ℝ))) w) :
    (∀ t, ((R.toLinearMap - 1) ^ (d + 1)) (w t) = 0) ∧
      PolynomialCurve (d + Module.finrank ℝ E) w := by
  have hu := fun n ↦ twistedDiff_polynomial R (ha n)
  exact ⟨h.annihilated _ hu, h.polynomial _ hu⟩

end SmoothDynamics.RankOne
