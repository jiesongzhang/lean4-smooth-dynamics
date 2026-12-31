/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the two growth laws at a Lyapunov hyperplane

The estimate in (2.2) of JZM:2701.0001v1 costs a polynomial in the radius and
a positive Hölder power of a distance. Even after the polynomial loss from
inverting the endpoint transformation the error still tends to zero.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SmoothDynamics.RankOne

/-- A polynomial weight times a geometric sequence vanishes. We include
`q = 0` without dividing by the ratio. -/
theorem polynomial_geometric_tendsto (C : ℝ) (d : ℕ) {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1) :
    Tendsto (fun n : ℕ ↦ C * (1 + (n : ℝ)) ^ d * q ^ n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one d hq h1
  have h' := h.const_mul ((2 : ℝ) ^ d)
  rw [mul_zero] at h'
  have h0 : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)) ^ d * q ^ n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
    · exact Eventually.of_forall fun n ↦ mul_nonneg (by positivity) (pow_nonneg hq n)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hm : 1 + (n : ℝ) ≤ 2 * n := by
        rw [two_mul]
        exact add_le_add hn' le_rfl
      calc
        (1 + (n : ℝ)) ^ d * q ^ n ≤ (2 * (n : ℝ)) ^ d * q ^ n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm d) (pow_nonneg hq n)
        _ = 2 ^ d * ((n : ℝ) ^ d * q ^ n) := by rw [mul_pow, mul_assoc]
  simpa only [mul_zero, mul_assoc] using h0.const_mul C

/-- The estimate for an error generator after applying the inverse growth
weight on the endpoint space. Here `u` is a nonnegative error, `δ` a distance.
The powers `d` and `e` account for two different polynomial losses. -/
theorem weighted_holder_tendsto {u δ : ℕ → ℝ} {A B C q θ : ℝ} {d e : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 0 ≤ q) (h1 : q < 1)
    (hθ : 0 < θ) (hu : ∀ n, 0 ≤ u n) (hδ : ∀ n, 0 ≤ δ n)
    (hsmall : ∀ n, δ n ≤ B * q ^ n)
    (hbound : ∀ n, u n ≤ C * (1 + (n : ℝ)) ^ e * δ n ^ θ) :
    Tendsto (fun n : ℕ ↦ A * (1 + (n : ℝ)) ^ d * u n) atTop (𝓝 0) := by
  have hlim := polynomial_geometric_tendsto (A * C * B ^ θ) (d + e)
    (Real.rpow_nonneg hq θ) (Real.rpow_lt_one hq h1 hθ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · exact fun n ↦ mul_nonneg (by positivity) (hu n)
  intro n
  have hpow := Real.rpow_le_rpow (hδ n) (hsmall n) hθ.le
  rw [Real.mul_rpow hB (pow_nonneg hq n), ← Real.rpow_pow_comm hq θ n] at hpow
  calc
    A * (1 + (n : ℝ)) ^ d * u n
        ≤ A * (1 + (n : ℝ)) ^ d *
            (C * (1 + (n : ℝ)) ^ e * (B ^ θ * (q ^ θ) ^ n)) :=
      mul_le_mul_of_nonneg_left
        ((hbound n).trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (by positivity)
    _ = A * C * B ^ θ * (1 + (n : ℝ)) ^ (d + e) * (q ^ θ) ^ n := by
      rw [pow_add]
      ring

end SmoothDynamics.RankOne
