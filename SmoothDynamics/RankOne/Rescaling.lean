/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HigherInterpolation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both derivative rates in plaque charts

For a small model norm `m` the oscillation estimate is combined with a
bound at twice the requested order. For large `m` the chain rule for
a dilation of the source recovers the original derivative. These two
arguments give the exponents of Lemma 2.4 at every positive order.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {m θ K : ℝ}

/-- Dilation of the source multiplies the `j`-th derivative by `a^j`.
This identity is local and requires no smooth extension of the chart. -/
theorem iteratedFDeriv_dilation (j : ℕ) (a : ℝ) (u : E → F) :
    iteratedFDeriv ℝ j (fun y => u (a • y)) = a ^ j • (fun y => iteratedFDeriv ℝ j u (a • y)) := by
  induction j with
  | zero =>
    simp only [pow_zero, one_smul, iteratedFDeriv_zero_eq_comp, Function.comp_def]
  | succ j ih =>
    funext y
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih,
      Function.comp_apply, Pi.smul_apply, Function.comp_apply,
      fderiv_const_smul_field (𝕜 := ℝ) (f := fun w : E => iteratedFDeriv ℝ j u (a • w)) (a ^ j),
      Pi.smul_apply, fderiv_comp_smul, smul_smul, ← pow_succ, map_smul]

/-- Undo an arbitrary positive dilation centered at `x`. -/
theorem iteratedFDeriv_dilation_bound (j : ℕ) {a : ℝ} (ha : 0 < a)
    (hscaled : ‖iteratedFDeriv ℝ j (fun y => f (x + a • y)) 0‖ ≤ K) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ K / a ^ j := by
  let u : E → F := fun y => f (x + y)
  change ‖iteratedFDeriv ℝ j (fun y => u (a • y)) 0‖ ≤ K at hscaled
  rw [iteratedFDeriv_dilation, Pi.smul_apply, smul_zero, norm_smul,
    Real.norm_of_nonneg (pow_nonneg ha.le j)] at hscaled
  dsimp only [u] at hscaled
  rw [iteratedFDeriv_comp_add_left, add_zero, mul_comm] at hscaled
  exact (le_div_iff₀ (pow_pos ha j)).mpr hscaled

/-- The expansion branch, including the fixed chart scale `c`. -/
theorem iteratedFDeriv_large_model_bound (j : ℕ) {c : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hscaled : ‖iteratedFDeriv ℝ j (fun y => f (x + (c * m ^ (-(1 / θ))) • y)) 0‖ ≤ K) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ K / c ^ j * m ^ ((j : ℝ) / θ) := by
  have h := iteratedFDeriv_dilation_bound j (mul_pos hc (Real.rpow_pos_of_pos hm _)) hscaled
  rw [mul_pow, ← Real.rpow_mul_natCast hm.le, show -(1 / θ) * (j : ℝ) = -(j / θ) by ring,
    Real.rpow_neg hm.le, div_mul_eq_div_div, div_inv_eq_mul] at h
  exact h

/-- Explicit constant for the contracting branch. -/
noncomputable def smallModelConstant (j : ℕ) (R C K : ℝ) : ℝ :=
  let r := j + j
  let d := R / ((r : ℝ) * r)
  (2 ^ r * (2 * C) + (r : ℝ) + 1) ^ j * (1 + K) / d ^ j

/-- A common bound at order `2j` and oscillation `C m^θ` give decay
`m^(θ/2)` of the derivative of order `j`. -/
theorem iteratedFDeriv_small_model_bound {j : ℕ} {C R : ℝ} (hj : 0 < j)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hR : 0 < R) (hR₁ : R ≤ 1)
    (hf : ∀ y ∈ closedBall x R, ContDiffAt ℝ ∞ f y)
    (htop : ∀ y ∈ closedBall x R, ‖iteratedFDeriv ℝ (j + j) f y‖ ≤ K)
    (hosc : ∀ y ∈ closedBall x R, ‖f y - f x‖ ≤ C * m ^ θ) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ smallModelConstant j R C K * m ^ (θ / 2) := by
  let r := j + j
  let d := R / ((r : ℝ) * r)
  let t := m ^ ((θ / 2) / (j : ℝ))
  let h := d * t
  let S := (1 + K) * m ^ θ
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hr : 1 ≤ r := by dsimp only [r]; omega
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrr := one_le_mul_of_one_le_of_one_le hr' hr'
  have hrr₀ := zero_lt_one.trans_le hrr
  have hd : 0 < d := div_pos hR hrr₀
  have hd₁ : d ≤ 1 := (div_le_one hrr₀).mpr (hR₁.trans hrr)
  have ht : 0 < t := Real.rpow_pos_of_pos hm _
  have ht₁ : t ≤ 1 := Real.rpow_le_one hm.le hm₁ (div_nonneg (by positivity) hj'.le)
  have hh : 0 < h := mul_pos hd ht
  have hS : 0 ≤ S := mul_nonneg (by positivity) (Real.rpow_nonneg hm.le θ)
  have hsub : closedBall x ((r : ℝ) * r * h) ⊆ closedBall x R := by
    apply closedBall_subset_closedBall
    dsimp only [h, d]
    rw [← mul_assoc, mul_div_cancel₀ _ hrr₀.ne']
    exact mul_le_of_le_one_right hR.le ht₁
  have htj : t ^ j = m ^ (θ / 2) := by
    dsimp only [t]
    rw [← Real.rpow_mul_natCast hm.le, div_mul_cancel₀ _ hj'.ne']
  have htr : t ^ r = m ^ θ := by
    dsimp only [r]
    rw [pow_add, htj, ← Real.rpow_add hm, add_halves]
  have htop' : ∀ y ∈ closedBall x ((r : ℝ) * r * h),
      ‖iteratedFDeriv ℝ r f y‖ * h ^ r ≤ S := by
    intro y hy
    have hpow := pow_le_pow_left₀ hh.le (show h ≤ t from mul_le_of_le_one_left ht.le hd₁) r
    rw [htr] at hpow
    exact mul_le_mul ((htop y (hsub hy)).trans (le_add_of_nonneg_left zero_le_one))
      hpow (pow_nonneg hh.le _) (by positivity)
  have hinc : ∀ y ∈ closedBall x ((r : ℝ) * r * h), ∀ z ∈ closedBall x ((r : ℝ) * r * h),
      ‖z - y‖ = h → ‖f z - f y‖ ≤ 2 * C * S := by
    intro y hy z hz _
    have htri := dist_triangle (f z) (f x) (f y)
    rw [dist_comm (f x)] at htri
    simp only [dist_eq_norm] at htri
    have hle : m ^ θ ≤ S := le_mul_of_one_le_left (Real.rpow_nonneg hm.le θ)
      (le_add_of_nonneg_right hK)
    linarith only [htri, hosc y (hsub hy), hosc z (hsub hz), mul_le_mul_of_nonneg_left hle hC]
  have hbound := scaled_derivative_bound hh (mul_nonneg zero_le_two hC) hS
    (fun y hy => hf y (hsub hy)) htop' hinc j j hj rfl x (mem_closedBall_self (by positivity))
  have hpow : m ^ θ = m ^ (θ / 2) * m ^ (θ / 2) := by rw [← Real.rpow_add hm, add_halves]
  dsimp only [h, S] at hbound
  rw [mul_pow, htj, hpow] at hbound
  have hm' : 0 < m ^ (θ / 2) := Real.rpow_pos_of_pos hm _
  change ‖iteratedFDeriv ℝ j f x‖ ≤
    (2 ^ r * (2 * C) + (r : ℝ) + 1) ^ j * (1 + K) / d ^ j * m ^ (θ / 2)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hd j)).mpr
  apply (mul_le_mul_iff_left₀ hm').mp
  simpa only [mul_assoc] using hbound

end SmoothDynamics.RankOne
