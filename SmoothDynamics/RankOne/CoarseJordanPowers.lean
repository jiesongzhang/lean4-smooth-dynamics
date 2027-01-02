/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth on a generalized eigenspace

The constant in the power bound is independent of the vector in the kernel
of the given power. This permits successive applications to different
generators. The inverse equation uses the same nilpotence index.
-/

@[expose] public section

namespace SmoothDynamics.RankOne.Coarse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The scalar estimate for one step of the Jordan recurrence. -/
private theorem jordan_step {C B r t s v : ℝ} (d n : ℕ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : 0 ≤ v) (hB : 0 ≤ B) (h : C * t ≤ B * r) :
    r * (B * s ^ (d + 1) * r ^ n * v) + C * s ^ d * r ^ n * (t * v) ≤
      B * (s + 1) ^ (d + 1) * r ^ (n + 1) * v := by
  calc
    _ = r * (B * s ^ (d + 1) * r ^ n * v) + (C * t) * (s ^ d * r ^ n * v) := by ring
    _ ≤ r * (B * s ^ (d + 1) * r ^ n * v) + (B * r) * (s ^ d * r ^ n * v) :=
      add_le_add_right (mul_le_mul_of_nonneg_right h (by positivity)) _
    _ = B * (s ^ d * (s + 1)) * r ^ (n + 1) * v := by ring
    _ ≤ _ := by
      rw [pow_succ (s + 1)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hs (le_add_of_nonneg_right zero_le_one) d) (by positivity)) hB)
        (by positivity)) hv

/-- Uniform polynomial loss on the kernel of a power of the shifted operator. -/
theorem jordan_power_bound (T : E →L[ℂ] E) {μ : ℂ} (hμ : 0 < ‖μ‖) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ((T - μ • 1) ^ d) x = 0 → ∀ n : ℕ,
      ‖(T ^ n) x‖ ≤ C * (1 + (n : ℝ)) ^ d * ‖μ‖ ^ n * ‖x‖ := by
  induction d with
  | zero =>
    refine ⟨0, le_rfl, fun x hx n ↦ ?_⟩
    rw [pow_zero, one_apply_eq_self] at hx
    simp [hx]
  | succ d ih =>
    obtain ⟨C, hC, h⟩ := ih
    let N := T - μ • 1
    let B := 1 + C * ‖N‖ / ‖μ‖
    have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
    have ht : C * ‖N‖ ≤ B * ‖μ‖ := (div_le_iff₀ hμ).mp (le_add_of_nonneg_left zero_le_one)
    refine ⟨B, zero_le_one.trans hb, fun x hx n ↦ ?_⟩
    rw [pow_succ, mul_apply_eq_comp] at hx
    have hN := h (N x) hx
    induction n with
    | zero =>
      rw [pow_zero, one_apply_eq_self, Nat.cast_zero, add_zero, one_pow, pow_zero, mul_one, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg x) hb
    | succ n hn =>
      have he : (T ^ (n + 1)) x = μ • (T ^ n) x + (T ^ n) (N x) := by
        rw [pow_succ, mul_apply_eq_comp]
        change (T ^ n) (T x) = μ • (T ^ n) x + (T ^ n) (T x - μ • x)
        rw [map_sub, map_smul, add_sub_cancel]
      rw [he, Nat.cast_succ, ← add_assoc]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      refine (add_le_add (mul_le_mul_of_nonneg_left hn hμ.le)
        ((hN n).trans (mul_le_mul_of_nonneg_left (N.le_opNorm x) (by positivity)))).trans ?_
      exact jordan_step d n hμ.le (by positivity) (norm_nonneg _) (zero_le_one.trans hb) ht

/-- Reciprocal eigenvalue for the inverse on each generalized eigenspace. -/
theorem jordan_inverse {T S : E →L[ℂ] E} (hs : S * T = 1) (ht : T * S = 1)
    {μ : ℂ} (hμ : μ ≠ 0) {x : E} {d : ℕ} (hx : ((T - μ • 1) ^ d) x = 0) :
    ((S - μ⁻¹ • 1) ^ d) x = 0 := by
  have hc : Commute S (T - μ • 1) := by
    change S * (T - μ • 1) = (T - μ • 1) * S
    rw [mul_sub, sub_mul, hs, ht, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have he : S - μ⁻¹ • 1 = (-μ⁻¹) • (S * (T - μ • 1)) := by
    rw [mul_sub, hs, mul_smul_comm, mul_one, smul_sub, smul_smul, neg_mul,
      inv_mul_cancel₀ hμ, neg_smul, neg_smul, one_smul, neg_sub_neg]
  rw [he, smul_pow, hc.mul_pow, smul_apply, mul_apply_eq_comp, hx, map_zero, smul_zero]

end SmoothDynamics.RankOne.Coarse
