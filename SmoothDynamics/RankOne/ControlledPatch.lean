/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Campanato
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lipschitz estimates for a polynomial and its remainder

We iterate the estimate for the remainder directly. This avoids
distinguishing integer and noninteger intermediate exponents.
-/

@[expose] public section

open Metric Set

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local polynomial model, with control of increments of both terms. -/
structure ControlledPatch (f p : E → ℝ) (x : E) (r A B : ℝ) : Prop where
  remainder : ∀ y ∈ ball x r, ∀ z ∈ ball x r,
    |(f y - p y) - (f z - p z)| ≤ A * ‖y - z‖
  model : ∀ y ∈ ball x r, ∀ z ∈ ball x r, |p y - p z| ≤ B * ‖y - z‖

/-- An approximation of order `s` in the seminorm of Lipschitz functions.
The center and scale range independently over a neighborhood. -/
def FlatAt {ι : Type*} (f : ι → E → ℝ) (a : E) (T s : ℝ) : Prop :=
  ∃ (R L : ℝ) (N : ℕ), 0 < R ∧ 0 < L ∧ ∀ i, ∀ x ∈ ball a T, ∀ r ∈ Ioo (0 : ℝ) R,
    ∃ p : E → ℝ, PatchPolynomial N p ∧ ControlledPatch (f i) p x r (L * r ^ (s - 1)) L

variable {ι : Type*} {f : ι → E → ℝ} {a : E} {ρ B s t : ℝ}

omit [NormedSpace ℝ E] in
private theorem inside_margin {x y : E} {r : ℝ}
    (hx : x ∈ ball a t) (hr : r ≤ ρ - t) (hy : y ∈ ball x r) : y ∈ ball a ρ := by
  rw [mem_ball] at hx hy ⊢
  exact (dist_triangle _ x _).trans_lt (by linarith)

/-- The initial model is identically zero. -/
theorem flat_one (hρ : t < ρ) (hB : 0 < B)
    (hf : ∀ i, ∀ y ∈ ball a ρ, ∀ z ∈ ball a ρ, |f i y - f i z| ≤ B * ‖y - z‖) :
    FlatAt f a t 1 := by
  refine ⟨ρ - t, B, 0, sub_pos.mpr hρ, hB, fun i x hx r hr ↦ ?_⟩
  refine ⟨_, PatchPolynomial.constant 0 0, ?_, ?_⟩
  · intro y hy z hz
    simpa using hf i y (inside_margin hx hr.2.le hy) z (inside_margin hx hr.2.le hz)
  · intro y _ z _
    simpa using mul_nonneg hB.le (norm_nonneg (y - z))

/-- On a smaller ball the Campanato estimate controls the Lipschitz
constant of the remainder. Subtraction then bounds the polynomial itself. -/
theorem flat_of_remainder {R C T : ℝ} {N : ℕ} {P : ι → E → ℝ → E → ℝ}
    (h : ∀ i, PatchApprox (ball a T) s R C N (f i) (P i))
    (hT : t < T) (hs : 1 < s) (hR : 0 < R) (hρ : t < ρ) (hB : 0 < B)
    (hf : ∀ i, ∀ y ∈ ball a ρ, ∀ z ∈ ball a ρ, |f i y - f i z| ≤ B * ‖y - z‖)
    {A : ℝ} (hA : 0 < A)
    (hrem : ∀ i, ∀ x ∈ ball a T, ∀ r ∈ Ioo (0 : ℝ) R, ∀ y ∈ ball a T ∩ ball x (r / 4),
      ∀ z ∈ ball a T ∩ ball x (r / 4),
      |(f i y - P i x r y) - (f i z - P i x r z)| ≤ A * r ^ (s - 1) * ‖y - z‖) :
    FlatAt f a t s := by
  let L := B + A * 4 ^ (s - 1)
  let b := min (min (R / 4) 1) (min (T - t) (ρ - t))
  have h₁ := sub_pos.mpr hT
  have h₂ := sub_pos.mpr hρ
  refine ⟨b, L, N, by unfold b; positivity, by unfold L; positivity, ?_⟩
  intro i x hx r hr
  have ht : b ≤ T - t := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu : b ≤ ρ - t := le_trans (min_le_right _ _) (min_le_right _ _)
  have h1 : r ≤ 1 := hr.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h4 : 4 * r ∈ Ioo (0 : ℝ) R := by
    have hb : b ≤ R / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    exact ⟨mul_pos (by norm_num) hr.1, by linarith [hr.2]⟩
  have hxT := ball_subset_ball hT.le hx
  have haux (y) (hy : y ∈ ball x r) : y ∈ ball a T ∩ ball x (4 * r / 4) :=
    ⟨inside_margin hx (hr.2.le.trans ht) hy,
      by rwa [show 4 * r / 4 = r by ring]⟩
  have he (y) (hy : y ∈ ball x r) (z) (hz : z ∈ ball x r) :
      |(f i y - P i x (4 * r) y) - (f i z - P i x (4 * r) z)| ≤
        A * 4 ^ (s - 1) * r ^ (s - 1) * ‖y - z‖ := by
    rw [mul_assoc A, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.1.le]
    exact hrem i x hxT _ h4 y (haux y hy) z (haux z hz)
  refine ⟨_, (h i).polynomial x hxT _ h4, ?_, ?_⟩
  · intro y hy z hz
    have hL : A * 4 ^ (s - 1) ≤ L := le_add_of_nonneg_left hB.le
    exact (he y hy z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hr.1.le _)) (norm_nonneg _))
  · intro y hy z hz
    have he' := (he y hy z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hr.1.le h1 (by linarith)))
      (norm_nonneg _))
    have hfi := hf i y (inside_margin hx (hr.2.le.trans hu) hy)
      z (inside_margin hx (hr.2.le.trans hu) hz)
    unfold L
    rw [add_mul]
    rw [abs_le] at he' hfi ⊢
    constructor <;> linarith only [he'.1, he'.2, hfi.1, hfi.2]

end SmoothDynamics.RankOne
