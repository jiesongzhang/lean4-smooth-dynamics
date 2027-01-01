/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.FiniteDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder interpolation at arbitrary finite order

Work on a closed ball of radius `R ≤ 1` about an interior point `x`.
After fixing a step `h`, bound `h^j ‖Dʲ f‖` successively for `j = r, ..., 1`.
At order `j` the estimate is needed only on the ball of radius `j r h`.
The choice `h = (R / r²) (1 + a)^(-1/(r - θ))` yields exactly the
interpolation powers used in the proof of the absorption lemma.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

/-- A bound at the top order on the radius-`r²h` ball and a bound
on increments at distance `h` give bounds for the scaled derivatives
at every positive order through `r`. -/
theorem scaled_derivative_bound {r : ℕ} {h H S : ℝ}
    (hh : 0 < h) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hf : ∀ y ∈ closedBall x ((r : ℝ) * r * h), ContDiffAt ℝ ∞ f y)
    (htop : ∀ y ∈ closedBall x ((r : ℝ) * r * h), ‖iteratedFDeriv ℝ r f y‖ * h ^ r ≤ S)
    (hosc : ∀ y ∈ closedBall x ((r : ℝ) * r * h), ∀ z ∈ closedBall x ((r : ℝ) * r * h),
      ‖z - y‖ = h → ‖f z - f y‖ ≤ H * S)
    (k j : ℕ) (hj : 0 < j) (hjk : j + k = r) :
    ∀ y ∈ closedBall x ((j : ℝ) * r * h),
      ‖iteratedFDeriv ℝ j f y‖ * h ^ j ≤ (2 ^ r * H + r + 1) ^ k * S := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero] at hjk
    rw [hjk, pow_zero, one_mul]
    exact htop
  | succ k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hjr : n + 1 + 1 ≤ r := by omega
    have hjr' : ((n : ℝ) + 1 + 1) ≤ r := by exact_mod_cast hjr
    let C := 2 ^ r * H + (r : ℝ) + 1
    have hC : 1 ≤ C := le_add_of_nonneg_left (by positivity)
    let K := C ^ k * S / h ^ (n + 2)
    have hK : 0 ≤ K := div_nonneg
      (mul_nonneg (pow_nonneg (zero_le_one.trans hC) k) hS) (pow_nonneg hh.le _)
    intro y hy
    rw [Nat.cast_succ] at hy
    have hsmall : closedBall y (((n : ℝ) + 1) * h) ⊆
        closedBall x (((n : ℝ) + 1 + 1) * r * h) := by
      intro z hz
      rw [mem_closedBall] at hz hy ⊢
      linarith only [dist_triangle z y x, hz, hy, hh, mul_le_mul_of_nonneg_right hjr' hh.le]
    have hlarge : closedBall x (((n : ℝ) + 1 + 1) * r * h) ⊆
        closedBall x ((r : ℝ) * r * h) :=
      closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hjr' (Nat.cast_nonneg _)) hh.le)
    have hsub := hsmall.trans hlarge
    have hnext : ∀ z ∈ closedBall y (((n : ℝ) + 1) * h), ‖iteratedFDeriv ℝ (n + 2) f z‖ ≤ K := by
      intro z hz
      apply (le_div_iff₀ (pow_pos hh (n + 2))).mpr
      have hi := ih (n + 1 + 1) (by omega) (by omega)
      rw [Nat.cast_succ, Nat.cast_succ] at hi
      exact hi z (hsmall hz)
    have hbound := finite_difference_bound n hh hK (mul_nonneg hH hS)
      (fun z hz => hf z (hsub hz)) hnext
      (fun z hz w hw => hosc z (hsub hz) w (hsub hw))
    have hcoef : 2 ^ n * (H * S) ≤ 2 ^ r * H * (C ^ k * S) := by
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n ≤ r)) hH)
        (le_mul_of_one_le_left hS (one_le_pow₀ hC)) hS (by positivity)
    have horder : ((n : ℝ) + 1) * (C ^ k * S) ≤ ((r : ℝ) + 1) * (C ^ k * S) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) hS)
    refine hbound.trans ?_
    dsimp only [K]
    rw [mul_assoc ((n : ℝ) + 1), div_mul_cancel₀ _ (pow_pos hh _).ne']
    calc
      _ ≤ 2 ^ r * H * (C ^ k * S) + ((r : ℝ) + 1) * (C ^ k * S) := add_le_add hcoef horder
      _ = C ^ (k + 1) * S := by
        rw [pow_succ, ← add_mul]
        dsimp only [C]
        ring

/-- One constant works for every order `1 ≤ j ≤ r` and for every pair of
real normed spaces. -/
noncomputable def interpolationConstant (r : ℕ) (H R : ℝ) : ℝ :=
  (2 ^ r * H + (r : ℝ) + 1) ^ r / (R / ((r : ℝ) * r)) ^ r

/-- The interpolation exponents from the proof of Lemma 2.1. The case
`θ = 0` only requires a uniform bound on increments. -/
theorem iteratedFDeriv_holder_interpolation {r j : ℕ} {θ R H a : ℝ}
    (hj : 0 < j) (hjr : j ≤ r) (hθ₀ : 0 ≤ θ) (hθ : θ < r)
    (hR : 0 < R) (hR₁ : R ≤ 1) (hH : 0 ≤ H) (ha : 0 ≤ a)
    (hf : ∀ y ∈ closedBall x R, ContDiffAt ℝ ∞ f y)
    (htop : ∀ y ∈ closedBall x R, ‖iteratedFDeriv ℝ r f y‖ ≤ a)
    (hholder : ∀ y ∈ closedBall x R, ∀ z ∈ closedBall x R, ‖f z - f y‖ ≤ H * ‖z - y‖ ^ θ) :
    ‖iteratedFDeriv ℝ j f x‖ ≤
      interpolationConstant r H R * (1 + a) ^ (((j : ℝ) - θ) / (r - θ)) := by
  let C := 2 ^ r * H + (r : ℝ) + 1
  let d := R / ((r : ℝ) * r)
  let e := -((r : ℝ) - θ)⁻¹
  let z := (1 + a) ^ e
  let h := d * z
  have hC : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hj.trans_le hjr)
  have hrr : (1 : ℝ) ≤ (r : ℝ) * r := one_le_mul_of_one_le_of_one_le hr₁ hr₁
  have hrr₀ := zero_lt_one.trans_le hrr
  have hd : 0 < d := div_pos hR hrr₀
  have hd₁ : d ≤ 1 := (div_le_one hrr₀).mpr (hR₁.trans hrr)
  have hbase : 0 < 1 + a := by positivity
  have hz : 0 < z := Real.rpow_pos_of_pos hbase _
  have hz₁ : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right ha)
    (neg_nonpos.mpr (inv_nonneg.mpr (sub_nonneg.mpr hθ.le)))
  have hh : 0 < h := mul_pos hd hz
  have hhz : h ≤ z := mul_le_of_le_one_left hz.le hd₁
  have hsub : closedBall x ((r : ℝ) * r * h) ⊆ closedBall x R := by
    apply closedBall_subset_closedBall
    dsimp only [h, d]
    rw [← mul_assoc, mul_div_cancel₀ _ hrr₀.ne']
    exact mul_le_of_le_one_right hR.le hz₁
  have hpow : ∀ i : ℕ, z ^ θ = (1 + a) ^ (((i : ℝ) - θ) / (r - θ)) * z ^ i := by
    intro i
    dsimp only [z]
    rw [← Real.rpow_mul hbase.le, ← Real.rpow_mul_natCast hbase.le, ← Real.rpow_add hbase]
    congr 1
    dsimp only [e]
    rw [div_eq_mul_inv]
    ring
  have htop' : ∀ y ∈ closedBall x ((r : ℝ) * r * h),
      ‖iteratedFDeriv ℝ r f y‖ * h ^ r ≤ z ^ θ := by
    intro y hy
    rw [hpow r, div_self (sub_pos.mpr hθ).ne', Real.rpow_one]
    exact mul_le_mul ((htop y (hsub hy)).trans (le_add_of_nonneg_left zero_le_one))
      (pow_le_pow_left₀ hh.le hhz _) (pow_nonneg hh.le _) hbase.le
  have hosc : ∀ y ∈ closedBall x ((r : ℝ) * r * h), ∀ w ∈ closedBall x ((r : ℝ) * r * h),
      ‖w - y‖ = h → ‖f w - f y‖ ≤ H * z ^ θ := by
    intro y hy w hw hyw
    exact (hholder y (hsub hy) w (hsub hw)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hyw.trans_le hhz) hθ₀) hH)
  have hbound := scaled_derivative_bound hh hH (Real.rpow_nonneg hz.le θ)
    (fun y hy => hf y (hsub hy)) htop' hosc (r - j) j hj (Nat.add_sub_of_le hjr)
    x (mem_closedBall_self (by positivity))
  have hs : ‖iteratedFDeriv ℝ j f x‖ * (d ^ r * z ^ j) ≤ C ^ r * z ^ θ := by
    refine le_trans ?_ (hbound.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hC (Nat.sub_le r j)) (Real.rpow_nonneg hz.le θ)))
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg (iteratedFDeriv ℝ j f x))
    rw [show h = d * z from rfl, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le hd₁ hjr) (pow_nonneg hz.le _)
  rw [hpow j, ← mul_assoc, ← mul_assoc] at hs
  have hs' := (mul_le_mul_iff_left₀ (pow_pos hz j)).mp hs
  unfold interpolationConstant
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (pow_pos hd r)).mpr hs'

end SmoothDynamics.RankOne
