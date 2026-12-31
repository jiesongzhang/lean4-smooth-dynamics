/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Endpoint
public import SmoothDynamics.RankOne.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The projection identity from estimates in model coordinates

The separation step of Proposition 2.3 uses logarithmic coordinates on the
model. The transformations of the parameter space need only be bijections.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SmoothDynamics.RankOne

variable {X V : Type*} [NormedAddCommGroup X] [NormedAddCommGroup V]

/-- Equation (2.2) with a polynomial radius loss. The exponent can be
enlarged to an integer since the radius factor is at least one. -/
structure PolynomialHolder (H : X → V) (C θ : ℝ) (d : ℕ) : Prop where
  at_zero : H 0 = 0
  constant_nonneg : 0 ≤ C
  exponent_pos : 0 < θ
  exponent_le : θ ≤ 1
  bound : ∀ x y, ‖H x - H y‖ ≤ C * (1 + ‖x‖ + ‖y‖) ^ d * ‖x - y‖ ^ θ

variable {H : X → V} {C θ : ℝ} {d : ℕ}

/-- Polynomial growth of the parametrization itself. -/
theorem PolynomialHolder.growth (h : PolynomialHolder H C θ d) (x : X) :
    ‖H x‖ ≤ C * (1 + ‖x‖) ^ (d + 1) := by
  have hb := h.bound x 0
  rw [h.at_zero, sub_zero, norm_zero, add_zero, sub_zero] at hb
  have hc := h.constant_nonneg
  have hp : ‖x‖ ^ θ ≤ 1 + ‖x‖ := calc
    _ ≤ (1 + ‖x‖) ^ θ := Real.rpow_le_rpow (norm_nonneg x)
      (le_add_of_nonneg_left zero_le_one) h.exponent_pos.le
    _ ≤ (1 + ‖x‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg x)) h.exponent_le
    _ = _ := Real.rpow_one _
  rw [pow_succ, ← mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left hp (by positivity))

/-- An endpoint orbit with a polynomial norm bound has a polynomial
image under the parametrization, with explicit degree. -/
theorem PolynomialHolder.on_orbit (h : PolynomialHolder H C θ d) {u : ℕ → X}
    {B : ℝ} {e : ℕ} (hu : ∀ n, ‖u n‖ ≤ B * (1 + (n : ℝ)) ^ e) (n : ℕ) :
    ‖H (u n)‖ ≤ C * (1 + B) ^ (d + 1) * (1 + (n : ℝ)) ^ (e * (d + 1)) := by
  have hc := h.constant_nonneg
  have hone : 1 ≤ (1 + (n : ℝ)) ^ e := one_le_pow₀ (by simp)
  have hle : 1 + ‖u n‖ ≤ (1 + B) * (1 + (n : ℝ)) ^ e := by
    rw [add_mul, one_mul]
    exact add_le_add hone (hu n)
  refine (h.growth _).trans ?_
  rw [pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) hc

/-- Compare two model orbits, one polynomially bounded and the other
exponentially close to the first. Their images approach each other faster
than every inverse polynomial. -/
theorem PolynomialHolder.compare (h : PolynomialHolder H C θ d) {u v : ℕ → X}
    {B M q : ℝ} {e : ℕ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hq : 0 ≤ q) (h1 : q < 1)
    (hv : ∀ n, ‖v n‖ ≤ M * (1 + (n : ℝ)) ^ e)
    (hdist : ∀ n, ‖u n - v n‖ ≤ B * q ^ n) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)) ^ k * ‖H (u n) - H (v n)‖) atTop (𝓝 0) := by
  have hc := h.constant_nonneg
  have hb (n : ℕ) : ‖H (u n) - H (v n)‖ ≤
      C * (1 + B + 2 * M) ^ d * (1 + (n : ℝ)) ^ (e * d) * ‖u n - v n‖ ^ θ := by
    have hone : 1 ≤ (1 + (n : ℝ)) ^ e := one_le_pow₀ (by simp)
    have hu : ‖u n - v n‖ ≤ B :=
      (hdist n).trans (mul_le_of_le_one_right hB (pow_le_one₀ hq h1.le))
    have htri : ‖u n‖ ≤ ‖u n - v n‖ + ‖v n‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u n - v n) (v n)
    have hr : 1 + ‖u n‖ + ‖v n‖ ≤ (1 + B + 2 * M) * (1 + (n : ℝ)) ^ e := by
      nlinarith [hv n, mul_le_mul_of_nonneg_left hone hB]
    refine (h.bound _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) hc
  have ht := weighted_holder_tendsto (d := k) (C := C * (1 + B + 2 * M) ^ d)
    (u := fun n ↦ ‖H (u n) - H (v n)‖) (δ := fun n ↦ ‖u n - v n‖)
    zero_le_one hB (by positivity)
    hq h1 h.exponent_pos (fun n ↦ norm_nonneg _) (fun n ↦ norm_nonneg _) hdist hb
  simpa only [one_mul] using ht

variable [NormedSpace ℝ V]

/-- The wall argument, from growth of model orbits to (2.5).

The endpoint bound uses the same degree in both time directions, as in
(2.4). All prefactors, and even the exponential rate, may depend on the
chosen parameter. No exponent is assumed for the linear maps on the jet
space. -/
theorem wall_projection [FiniteDimensional ℝ V] (h : PolynomialHolder H C θ d)
    (π : X → X) (D : ℕ → X ≃ X) (T : ℕ → V ≃ₗ[ℝ] V) (e : ℕ)
    (heq : ∀ n x, T n (H x) = H (D n x))
    (hcomm : ∀ n x, D n (π x) = π (D n x))
    (hend : ∀ x, ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      ‖D n (π x)‖ + ‖(D n).symm (π x)‖ ≤ M * (1 + (n : ℝ)) ^ e)
    (hfast : ∀ x, ∃ B q : ℝ, 0 ≤ B ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ n, ‖D n x - D n (π x)‖ ≤ B * q ^ n) :
    ∃ P : V →ₗ[ℝ] V, IsIdempotentElem P ∧ LinearMap.range P = endpointSpan H π ∧
      errorSpan H π ≤ LinearMap.ker P ∧ (∀ v ∈ endpointSpan H π, P v = v) ∧
      ∀ x, P (H x) = H (π x) := by
  let k := e * (d + 1)
  refine exists_jet_projection_of_generators H π T
    (fun n ↦ (1 + (n : ℝ)) ^ k) (fun _ ↦ by positivity) ?_ ?_ ?_
  · intro n x
    rw [heq, hcomm]
    unfold endpointSpan
    exact Submodule.subset_span ⟨D n x, rfl⟩
  · intro x
    obtain ⟨M, _, hbound⟩ := hend x
    have hinv (n : ℕ) : ‖(D n).symm (π x)‖ ≤ M * (1 + (n : ℝ)) ^ e :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hbound n)
    refine ⟨C * (1 + M) ^ (d + 1), fun n ↦ ?_⟩
    have hmap : (T n).symm (H (π x)) = H ((D n).symm (π x)) := by
      apply (T n).injective
      rw [LinearEquiv.apply_symm_apply, heq, Equiv.apply_symm_apply]
    rw [hmap]
    exact h.on_orbit (u := fun j ↦ (D j).symm (π x)) hinv n
  · intro x
    obtain ⟨M, hM, hbound⟩ := hend x
    obtain ⟨B, q, hB, hq, h1, hd⟩ := hfast x
    have hf (n : ℕ) : ‖D n (π x)‖ ≤ M * (1 + (n : ℝ)) ^ e :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hbound n)
    simp only [map_sub, heq]
    exact h.compare (u := fun j ↦ D j x) (v := fun j ↦ D j (π x)) hB hM hq h1 hf hd k

end SmoothDynamics.RankOne
