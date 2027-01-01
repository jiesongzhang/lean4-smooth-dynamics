/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Wall
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A wall with a neutral Jordan block and a quadratic embedding

Write the model coordinate as a pair (u,z), where u is in the plane.
The shear acts on the retained plane and z contracts by one half. Adding
the product zu makes the embedding nonlinear. There are Jordan blocks
on both sides of the separation, and linear loss in the Hölder bound.
-/

@[expose] public section

namespace SmoothDynamics.RankOne.JordanWall

noncomputable section

abbrev U := ℝ × ℝ
abbrev X := U × ℝ
abbrev V := X × U

/-- Shear through parameter a. -/
def shear (a : ℝ) : U ≃ₗ[ℝ] U where
  toFun u := (u.1 + a * u.2, u.2)
  invFun u := (u.1 - a * u.2, u.2)
  left_inv u := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv u := Prod.ext (sub_add_cancel _ _) rfl
  map_add' u v := by
    apply Prod.ext
    · change u.1 + v.1 + a * (u.2 + v.2) = (u.1 + a * u.2) + (v.1 + a * v.2)
      ring
    · rfl
  map_smul' r u := by
    apply Prod.ext
    · change r * u.1 + a * (r * u.2) = r * (u.1 + a * u.2)
      ring
    · rfl

/-- Scalar multiplication on either the line or the plane. -/
def scale (E : Type) [AddCommGroup E] [Module ℝ E] (c : ℝ) (hc : c ≠ 0) : E ≃ₗ[ℝ] E where
  toFun u := c • u
  invFun u := c⁻¹ • u
  left_inv u := inv_smul_smul₀ hc u
  right_inv u := smul_inv_smul₀ hc u
  map_add' u v := smul_add c u v
  map_smul' r u := smul_comm c r u

def q (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem q_ne (n : ℕ) : q n ≠ 0 := by unfold q; positivity

def D (n : ℕ) : X ≃ₗ[ℝ] X := (shear n).prodCongr (scale ℝ (q n) (q_ne n))

def T (n : ℕ) : V ≃ₗ[ℝ] V :=
  (D n).prodCongr ((shear n).trans (scale U (q n) (q_ne n)))

def π (x : X) : X := (x.1, 0)

def H (x : X) : V := (x, x.2 • x.1)

theorem equivariance (n : ℕ) (x : X) : T n (H x) = H (D n x) := by
  apply Prod.ext
  · rfl
  change q n • shear n (x.2 • x.1) = (q n * x.2) • shear n x.1
  rw [map_smul, smul_smul]

theorem commutes (n : ℕ) (x : X) : D n (π x) = π (D n x) := by
  apply Prod.ext
  · rfl
  change q n * 0 = 0
  exact mul_zero _

/-- The quadratic coordinate costs one power of the radius. -/
theorem holder : PolynomialHolder H 1 1 1 where
  at_zero := Prod.ext rfl (zero_smul ℝ (0 : U))
  constant_nonneg := zero_le_one
  exponent_pos := zero_lt_one
  exponent_le := le_rfl
  bound x y := by
    rw [pow_one, one_mul, Real.rpow_one, Prod.norm_def (H x - H y)]
    refine max_le ?_ ?_
    · change ‖x - y‖ ≤ _
      exact le_mul_of_one_le_left (norm_nonneg (x - y))
        ((le_add_of_nonneg_right (norm_nonneg x)).trans
          (le_add_of_nonneg_right (norm_nonneg y)))
    change ‖x.2 • x.1 - y.2 • y.1‖ ≤ _
    have hi : x.2 • x.1 - y.2 • y.1 =
        x.2 • (x.1 - y.1) + (x.2 - y.2) • y.1 := by
      rw [smul_sub, sub_smul, sub_add_sub_cancel]
    rw [hi]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h₁ : ‖x.2‖ * ‖x.1 - y.1‖ ≤ ‖x‖ * ‖x - y‖ :=
      mul_le_mul (norm_snd_le x) (norm_fst_le (x - y)) (norm_nonneg _) (norm_nonneg _)
    have h₂ : ‖x.2 - y.2‖ * ‖y.1‖ ≤ ‖x - y‖ * ‖y‖ :=
      mul_le_mul (norm_snd_le (x - y)) (norm_fst_le y) (norm_nonneg _) (norm_nonneg _)
    refine (add_le_add h₁ h₂).trans ?_
    rw [mul_comm ‖x - y‖ ‖y‖, ← add_mul, add_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg (x - y))

theorem shear_bound (a : ℝ) (u : U) :
    ‖shear a u‖ ≤ ‖u‖ * (1 + ‖a‖) := by
  rw [Prod.norm_def (shear a u), mul_add, mul_one]
  refine max_le ?_ ((norm_snd_le u).trans (le_add_of_nonneg_right (by positivity)))
  change ‖u.1 + a * u.2‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add (norm_fst_le u) ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_snd_le u) (norm_nonneg a)

/-- At the endpoint, invert only the shear. The expanding scalar is
applied to zero. -/
theorem endpoint (x : X) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
    ‖D n (π x)‖ + ‖(D n).symm (π x)‖ ≤ M * (1 + (n : ℝ)) ^ 1 := by
  refine ⟨‖x.1‖ + ‖x.1‖, by positivity, fun n ↦ ?_⟩
  have hf : D n (π x) = (shear (n : ℝ) x.1, (0 : ℝ)) := commutes n x
  have hi : (D n).symm (π x) = (shear (-(n : ℝ)) x.1, (0 : ℝ)) := by
    change ((x.1.1 - (n : ℝ) * x.1.2, x.1.2), (q n)⁻¹ * 0) =
      ((x.1.1 + -(n : ℝ) * x.1.2, x.1.2), (0 : ℝ))
    rw [neg_mul, ← sub_eq_add_neg, mul_zero]
  have hx (u : U) : ‖(u, (0 : ℝ))‖ = ‖u‖ := by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg u)]
  rw [hf, hi, pow_one, add_mul, hx, hx]
  have hn : ‖(n : ℝ)‖ = n := Real.norm_of_nonneg (Nat.cast_nonneg _)
  apply add_le_add
  · simpa only [hn] using shear_bound n x.1
  · simpa only [norm_neg, hn] using shear_bound (-(n : ℝ)) x.1

theorem separation (x : X) (n : ℕ) :
    ‖D n x - D n (π x)‖ = ‖x.2‖ * (1 / 2 : ℝ) ^ n := by
  rw [commutes]
  change ‖(shear (n : ℝ) x.1 - shear (n : ℝ) x.1, q n * x.2 - 0)‖ = _
  rw [sub_self, sub_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
    norm_mul, Real.norm_of_nonneg (show 0 ≤ q n by unfold q; positivity), mul_comm, q]

/-- The wall lemma applied to the nonlinear graph. -/
theorem exists_projection :
    ∃ P : V →ₗ[ℝ] V, IsIdempotentElem P ∧ ∀ x, P (H x) = H (π x) := by
  obtain ⟨P, hi, _, _, _, hp⟩ :=
    wall_projection holder π (fun n ↦ (D n).toEquiv) T 1 equivariance commutes endpoint
      (fun x ↦ ⟨‖x.2‖, 1 / 2, norm_nonneg _, by norm_num, by norm_num,
        fun n ↦ (separation x n).le⟩)
  exact ⟨P, hi, hp⟩

/-- The graph spans the entire target. Consequently the wall identity
also determines how the projection acts off the graph. -/
theorem off_graph (P : V →ₗ[ℝ] V) (h : ∀ x, P (H x) = H (π x))
    (u w : U) (z : ℝ) : P ((u, z), w) = ((u, 0), 0) := by
  have hw : H (w, 1) - H (w, 0) - H (0, 1) = ((0, 0), w) := by
    simp [H]
    rfl
  have hx : ((u, z), w) = H (u, 0) + H (0, z) +
      (H (w, 1) - H (w, 0) - H (0, 1)) := by
    rw [hw]
    simp [H]
  rw [hx]
  simp only [map_add, map_sub, h]
  simp [π, H]

end

end SmoothDynamics.RankOne.JordanWall
