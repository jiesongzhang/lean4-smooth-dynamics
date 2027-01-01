/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation and rescaling on a plaque chart

We work at the center of a ball in a real normed space. Two applications
of the mean value inequality give the first derivative estimate from a
second derivative bound. The choice of radius yields the interpolation
exponent of Lemma 2.1 at order two and the decay rate in Lemma 2.4 at
order one. The final estimates treat expansion by undoing a dilation.
-/

@[expose] public section

open Metric

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {h K δ : ℝ}

/-- Bound the derivative using an increment estimate on a sphere and
a modulus of continuity for the derivative throughout the ball. -/
theorem fderiv_bound_of_variation (hh : 0 < h) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hf : ∀ y ∈ closedBall x h, DifferentiableAt ℝ f y)
    (hder : ∀ z ∈ closedBall x h, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * h)
    (hosc : ∀ y, ‖y - x‖ = h → ‖f y - f x‖ ≤ δ) :
    ‖fderiv ℝ f x‖ ≤ (δ + K * h * h) / h := by
  have hs := convex_closedBall x h
  have hx : x ∈ closedBall x h := mem_closedBall_self hh.le
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  let y := x + h • v
  have hy : y - x = h • v := add_sub_cancel_left x (h • v)
  have hdist : ‖y - x‖ = h := by
    rw [hy, norm_smul, Real.norm_of_nonneg hh.le, hv, mul_one]
  have hy' : y ∈ closedBall x h := by rw [mem_closedBall, dist_eq_norm, hdist]
  have herror := hs.norm_image_sub_le_of_norm_fderiv_le' hf hder hx hy'
  rw [hdist] at herror
  have htri := norm_sub_norm_le (fderiv ℝ f x (y - x)) (f y - f x)
  rw [norm_sub_rev (fderiv ℝ f x (y - x)) (f y - f x)] at htri
  have hvec : ‖fderiv ℝ f x (y - x)‖ ≤ δ + K * h * h := by
    linarith only [htri, herror, hosc y hdist]
  rw [hy, map_smul, norm_smul, Real.norm_of_nonneg hh.le, mul_comm] at hvec
  exact (le_div_iff₀ hh).mpr hvec

/-- An oscillation bound on the sphere and a curvature bound throughout the
closed ball control the operator norm of the derivative at the center. -/
theorem fderiv_bound_at_scale (hh : 0 < h) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hf : ∀ y ∈ closedBall x h, DifferentiableAt ℝ f y)
    (hf' : ∀ y ∈ closedBall x h, DifferentiableAt ℝ (fderiv ℝ f) y)
    (hcurv : ∀ y ∈ closedBall x h, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K)
    (hosc : ∀ y, ‖y - x‖ = h → ‖f y - f x‖ ≤ δ) :
    ‖fderiv ℝ f x‖ ≤ (δ + K * h * h) / h := by
  have hs := convex_closedBall x h
  have hx : x ∈ closedBall x h := mem_closedBall_self hh.le
  have hder : ∀ z ∈ closedBall x h, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * h := by
    intro z hz
    have hd : ‖z - x‖ ≤ h := by simpa only [mem_closedBall, dist_eq_norm] using hz
    exact (hs.norm_image_sub_le_of_norm_fderiv_le hf' hcurv hx hz).trans
      (mul_le_mul_of_nonneg_left hd hK)
  exact fderiv_bound_of_variation hh hK hδ hf hder hosc

/-- The interpolation exponent `(1 - θ) / (2 - θ)` on a ball of
radius at most one. The endpoint `θ = 0` allows a bound on increments. -/
theorem fderiv_holder_interpolation_on_ball {θ H R : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hR : 0 < R) (hR1 : R ≤ 1)
    (hf : ∀ y ∈ closedBall x R, DifferentiableAt ℝ f y)
    (hf' : ∀ y ∈ closedBall x R, DifferentiableAt ℝ (fderiv ℝ f) y)
    (hcurv : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K)
    (hholder : ∀ y ∈ closedBall x R, ‖f y - f x‖ ≤ H * ‖y - x‖ ^ θ) :
    ‖fderiv ℝ f x‖ ≤ (H + 1) / R * (1 + K) ^ ((1 - θ) / (2 - θ)) := by
  let d := -(2 - θ)⁻¹
  let z := (1 + K) ^ d
  let t := R * z
  let γ := (1 - θ) / (2 - θ)
  have hden : 0 < 2 - θ := by linarith
  have hbase : 0 < 1 + K := by positivity
  have hz : 0 < z := Real.rpow_pos_of_pos hbase _
  have hz1 : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right hK) (neg_nonpos.mpr (inv_nonneg.mpr hden.le))
  have ht : 0 < t := mul_pos hR hz
  have htR : t ≤ R := mul_le_of_le_one_right hR.le hz1
  have htz : t ≤ z := mul_le_of_le_one_left hz.le hR1
  have hsub : closedBall x t ⊆ closedBall x R := closedBall_subset_closedBall htR
  have hosc : ∀ y, ‖y - x‖ = t → ‖f y - f x‖ ≤ H * z ^ θ := by
    intro y hy
    have hy' : y ∈ closedBall x t := by rw [mem_closedBall, dist_eq_norm, hy]
    exact (hholder y (hsub hy')).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hy.trans_le htz) hθ₀) hH)
  have hpow : z ^ θ = (1 + K) ^ γ * z := by
    dsimp only [z]
    rw [← Real.rpow_mul hbase.le, ← Real.rpow_add hbase]
    congr 1
    dsimp only [γ, d]
    rw [div_eq_mul_inv]
    ring
  have hscale : (1 + K) * z = (1 + K) ^ γ := by
    have heq : γ = 1 + d := by
      dsimp only [γ, d]
      rw [show 1 - θ = (2 - θ) - 1 by ring, sub_div, div_self hden.ne',
        one_div, sub_eq_add_neg]
    rw [heq, Real.rpow_add hbase, Real.rpow_one]
  have hkt : K * t * t ≤ (1 + K) ^ γ * z := by
    rw [← hscale]
    have h₁ := mul_le_mul (le_add_of_nonneg_left zero_le_one) htz ht.le hbase.le
    exact mul_le_mul h₁ htz ht.le (mul_nonneg hbase.le hz.le)
  refine (fderiv_bound_at_scale (x := x) (f := f) ht hK
    (mul_nonneg hH (Real.rpow_nonneg hz.le θ))
    (fun y hy => hf y (hsub hy)) (fun y hy => hf' y (hsub hy))
    (fun y hy => hcurv y (hsub hy)) hosc).trans ?_
  apply (div_le_iff₀ ht).mpr
  rw [hpow]
  calc
    H * ((1 + K) ^ γ * z) + K * t * t ≤ (H + 1) * (1 + K) ^ γ * z := by
      linarith only [hkt]
    _ = ((H + 1) / R * R) * (1 + K) ^ γ * z := by rw [div_mul_cancel₀ _ hR.ne']
    _ = (H + 1) / R * (1 + K) ^ γ * t := by
      dsimp only [t]
      ring

/-- The interpolation exponent `(1 - θ) / (2 - θ)` for first derivatives.
The endpoint `θ = 0` allows a uniform bound on increments. -/
theorem fderiv_holder_interpolation {θ H : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hf : ∀ y ∈ closedBall x 1, DifferentiableAt ℝ f y)
    (hf' : ∀ y ∈ closedBall x 1, DifferentiableAt ℝ (fderiv ℝ f) y)
    (hcurv : ∀ y ∈ closedBall x 1, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K)
    (hholder : ∀ y ∈ closedBall x 1, ‖f y - f x‖ ≤ H * ‖y - x‖ ^ θ) :
    ‖fderiv ℝ f x‖ ≤ (H + 1) * (1 + K) ^ ((1 - θ) / (2 - θ)) := by
  simpa only [div_one] using
    fderiv_holder_interpolation_on_ball hθ₀ hθ hH hK zero_lt_one le_rfl hf hf' hcurv hholder

/-- The contracting case of Lemma 2.4 for one derivative in a centered unit
chart. A uniform curvature bound and oscillation `C m^θ` give the decay
`(C + K) m^(θ/2)` for any positive model norm `m ≤ 1`. -/
theorem fderiv_small_model_bound {C m θ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hm : 0 < m) (hm1 : m ≤ 1) (hθ : 0 ≤ θ)
    (hf : ∀ y ∈ closedBall x 1, DifferentiableAt ℝ f y)
    (hf' : ∀ y ∈ closedBall x 1, DifferentiableAt ℝ (fderiv ℝ f) y)
    (hcurv : ∀ y ∈ closedBall x 1, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K)
    (hosc : ∀ y ∈ closedBall x 1, ‖f y - f x‖ ≤ C * m ^ θ) :
    ‖fderiv ℝ f x‖ ≤ (C + K) * m ^ (θ / 2) := by
  let t := m ^ (θ / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hm _
  have ht1 : t ≤ 1 := Real.rpow_le_one hm.le hm1 (div_nonneg hθ (by norm_num))
  have hsub : closedBall x t ⊆ closedBall x 1 := closedBall_subset_closedBall ht1
  have hosc' : ∀ y, ‖y - x‖ = t → ‖f y - f x‖ ≤ C * m ^ θ := by
    intro y hy
    apply hosc
    apply hsub
    rw [mem_closedBall, dist_eq_norm, hy]
  have hpow : m ^ θ = t * t := by
    dsimp only [t]
    rw [← Real.rpow_add hm, add_halves]
  refine (fderiv_bound_at_scale (x := x) (f := f) ht hK
    (mul_nonneg hC (Real.rpow_nonneg hm.le θ))
    (fun y hy => hf y (hsub hy)) (fun y hy => hf' y (hsub hy))
    (fun y hy => hcurv y (hsub hy)) hosc').trans ?_
  apply (div_le_iff₀ ht).mpr
  rw [hpow]
  change C * (t * t) + K * t * t ≤ (C + K) * t * t
  exact le_of_eq (by ring)

/-- Undo a dilation of the source chart at its center. -/
theorem fderiv_dilation_bound (hh : 0 < h) (hf : DifferentiableAt ℝ f x)
    (hscaled : ‖fderiv ℝ (fun v : E => f (x + h • v)) 0‖ ≤ K) :
    ‖fderiv ℝ f x‖ ≤ K / h := by
  let s : E → E := fun v => x + h • v
  let L := h • ContinuousLinearMap.id ℝ E
  have hs : HasFDerivAt s L 0 := L.hasFDerivAt.const_add x
  have hfs : HasFDerivAt f (fderiv ℝ f x) (s 0) := by
    simpa only [s, smul_zero, add_zero] using hf.hasFDerivAt
  have hcomp := hfs.comp 0 hs
  have heq : (fderiv ℝ f x).comp L = h • fderiv ℝ f x := by
    apply ContinuousLinearMap.ext
    intro v
    simp [L]
  change ‖fderiv ℝ (f ∘ s) 0‖ ≤ K at hscaled
  rw [hcomp.fderiv, heq, norm_smul, Real.norm_of_nonneg hh.le] at hscaled
  exact (le_div_iff₀ hh).mpr ((mul_comm _ _).trans_le hscaled)

/-- The expansion cost for one derivative after rescaling as in Lemma 2.4. -/
theorem fderiv_large_model_bound {m θ : ℝ} (hm : 0 < m) (hf : DifferentiableAt ℝ f x)
    (hscaled : ‖fderiv ℝ (fun v : E => f (x + m ^ (-(1 / θ)) • v)) 0‖ ≤ K) :
    ‖fderiv ℝ f x‖ ≤ K * m ^ (1 / θ) := by
  have hbound := fderiv_dilation_bound (Real.rpow_pos_of_pos hm (-(1 / θ))) hf hscaled
  rw [Real.rpow_neg hm.le, div_inv_eq_mul] at hbound
  exact hbound

end SmoothDynamics.RankOne
