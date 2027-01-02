/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ScaleComparison
import SmoothDynamics.RankOne.LipschitzApproximation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity from smooth approximation and scale comparison

The change of approximants is controlled on the overlap of successive
balls. When the exponent exceeds one, the Lipschitz estimate for the
remainder identifies the first derivative. Approximating that derivative
on a ball four times smaller gives the same problem with exponent one
less. Iteration gives all integer orders strictly below the exponent.
-/

@[expose] public section

open Metric Set Filter
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {s R : ℝ} {f : E → F} {P : E → ℝ → E → F}

namespace ScaleComparison

private theorem small_scales (hR : 0 < R) (hs : 0 < s) (C : ℝ) :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo (0 : ℝ) R) ∧
      Tendsto (fun n ↦ C * r n ^ s) atTop (𝓝 0) := by
  let r := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (R / 2)
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const (R / 2)
  refine ⟨r, ?_, ?_⟩
  · intro n
    exact ⟨by unfold r; positivity, lt_of_le_of_lt
      (mul_le_of_le_one_left (half_pos hR).le
        (pow_le_one₀ (by norm_num) (by norm_num))) (half_lt_self hR)⟩
  · simpa only [mul_zero] using (hlim.rpow_const_nhds_zero hs).const_mul C

/-- A positive approximation exponent implies continuity on the
set of centers. -/
theorem continuousOn (h : ScaleComparison U s R f P) (hs : 0 < s) :
    ContinuousOn f U := by
  obtain ⟨C, _, he⟩ := h.error
  obtain ⟨r, hr, ht⟩ := small_scales h.radius hs C
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε')).exists
  have hp := (h.smooth x hx _ (hr n)).continuous.continuousAt (x := x)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hp (ε / 3) hε'
  refine ⟨min δ (r n), lt_min hδ (hr n).1, ?_⟩
  intro y hy hy'
  have h₁ := he x hx _ (hr n) y ⟨hy, mem_ball.mpr (lt_min_iff.mp hy').2⟩
  have h₂ := he x hx _ (hr n) x ⟨hx, mem_ball_self (hr n).1⟩
  have h₃ := hd (lt_min_iff.mp hy').1
  rw [← dist_eq_norm] at h₁ h₂
  have hh := dist_triangle (f y) (P x (r n) y) (f x)
  have hk := dist_triangle (P x (r n) y) (P x (r n) x) (f x)
  rw [dist_comm (P x (r n) x) (f x)] at hk
  linarith only [h₁, h₂, h₃, hh, hk, hn]

variable [CompleteSpace F]

/-- Recover the derivative at each interior center by letting the
Lipschitz constants of the errors tend to zero. -/
theorem differentiableAt (h : ScaleComparison U s R f P) (ho : IsOpen U)
    (hs : 1 < s) {x : E} (hx : x ∈ U) : DifferentiableAt ℝ f x := by
  obtain ⟨A, hA, he⟩ := h.lipschitz_error hs
  obtain ⟨r, hr, ht⟩ := small_scales h.radius (sub_pos.mpr hs) A
  refine differentiableAt_of_lipschitz_errors (g := fun n ↦ P x (r n))
    (fun n ↦ (h.smooth x hx _ (hr n)).differentiable (by simp) x)
    (fun n ↦ mul_nonneg hA.le (Real.rpow_nonneg (hr n).1.le _)) ht ?_
  intro n
  have hn : x ∈ U ∩ ball x (r n / 4) :=
    ⟨hx, mem_ball_self (div_pos (hr n).1 (by norm_num))⟩
  filter_upwards [(ho.inter isOpen_ball).mem_nhds hn] with y hy
  exact he x hx _ (hr n) y hy x hn

end ScaleComparison

namespace UniformScaleComparison

variable {ι : Type*} {g : ι → E → F} {Q : ι → E → ℝ → E → F} [CompleteSpace F]

/-- The first derivative of a smooth approximant has the corresponding
approximation bound on the inner ball. -/
theorem derivative_error (h : UniformScaleComparison U s R g Q) (ho : IsOpen U)
    (hs : 1 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R, ∀ y ∈ U ∩ ball x (r / 4),
      ‖fderiv ℝ (g i) y - fderiv ℝ (Q i x r) y‖ ≤ A * r ^ (s - 1) := by
  obtain ⟨A, hA, he⟩ := h.lipschitz_error hs
  refine ⟨A, hA, ?_⟩
  intro i x hx r hr y hy
  have hf := ((h.member i).differentiableAt ho hs hy.1).hasFDerivAt
  have hp := ((h.smooth i x hx r hr).differentiable (by simp) y).hasFDerivAt
  apply (hf.sub hp).le_of_lip' (mul_nonneg hA.le (Real.rpow_nonneg hr.1.le _))
  filter_upwards [(ho.inter isOpen_ball).mem_nhds hy] with z hz
  exact he i x hx r hr z hz y hy

/-- After differentiation the hypotheses persist, with four times
smaller radii. -/
theorem derivative (h : UniformScaleComparison U s R g Q) (ho : IsOpen U) (hs : 1 < s) :
    UniformScaleComparison U (s - 1) (R / 4) (fun i ↦ fderiv ℝ (g i))
      (fun i x r ↦ fderiv ℝ (Q i x (4 * r))) := by
  have hr' (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (R / 4)) : 4 * r ∈ Ioo (0 : ℝ) R :=
    ⟨mul_pos (by norm_num) hr.1, by linarith [hr.2]⟩
  refine ⟨div_pos h.radius (by norm_num), ?_, ?_, ?_⟩
  · intro i x hx r hr
    exact (h.smooth i x hx _ (hr' r hr)).fderiv_right (by simp)
  · obtain ⟨A, hA, he⟩ := h.derivative_error ho hs
    refine ⟨A * 4 ^ (s - 1), by positivity, ?_⟩
    intro i x hx r hr y hy
    have hy' : y ∈ U ∩ ball x (4 * r / 4) := by rwa [show 4 * r / 4 = r by ring]
    have hb := he i x hx _ (hr' r hr) y hy'
    rw [Real.mul_rpow (by norm_num) hr.1.le, ← mul_assoc] at hb
    exact hb
  · intro j
    obtain ⟨M, hM, hb⟩ := h.overlap (j + 1)
    refine ⟨M * 4 ^ (s - 1 - j), by positivity, ?_⟩
    intro i x hx r hr y hy z hz
    have hr₁ := hr' r hr
    have hr₂ : 4 * r / 2 ∈ Ioo (0 : ℝ) R :=
      ⟨half_pos hr₁.1, (half_lt_self hr₁.1).trans hr₁.2⟩
    have hy' : y ∈ U ∩ ball x (4 * r / 4) :=
      ⟨hy.1, ball_subset_ball (by linarith [hr.1]) hy.2⟩
    have hz' : z ∈ ball y (4 * r / 8) := ball_subset_ball (by linarith [hr.1]) hz
    have hf : fderiv ℝ (Q i x (4 * r)) - fderiv ℝ (Q i y (4 * (r / 2))) =
        fderiv ℝ (Q i x (4 * r) - Q i y (4 * r / 2)) := by
      rw [show 4 * (r / 2) = 4 * r / 2 by ring]
      funext w
      exact (fderiv_sub ((h.smooth i x hx _ hr₁).differentiable (by simp) w)
        ((h.smooth i y hy.1 _ hr₂).differentiable (by simp) w)).symm
    have he := hb i x hx _ hr₁ y hy' z hz'
    rw [Nat.cast_add, Nat.cast_one, show s - ((j : ℝ) + 1) = s - 1 - j by ring,
      Real.mul_rpow (by norm_num) hr.1.le, ← mul_assoc] at he
    rw [hf, norm_iteratedFDeriv_fderiv]
    exact he

end UniformScaleComparison

namespace ScaleComparison

variable [CompleteSpace F]

/-- The first derivative of a smooth approximant has the corresponding
approximation bound on the inner ball. -/
theorem derivative_error (h : ScaleComparison U s R f P) (ho : IsOpen U)
    (hs : 1 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R, ∀ y ∈ U ∩ ball x (r / 4),
      ‖fderiv ℝ f y - fderiv ℝ (P x r) y‖ ≤ A * r ^ (s - 1) := by
  obtain ⟨A, ha, he⟩ := h.singleton.derivative_error ho hs
  exact ⟨A, ha, he ()⟩

/-- After differentiation the hypotheses persist, with four times
smaller radii. -/
theorem derivative (h : ScaleComparison U s R f P) (ho : IsOpen U) (hs : 1 < s) :
    ScaleComparison U (s - 1) (R / 4) (fderiv ℝ f) (fun x r ↦ fderiv ℝ (P x (4 * r))) := by
  exact (h.singleton.derivative ho hs).member ()

private theorem contDiffOn_aux {W : Type (max u v)} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {g : E → W} {Q : E → ℝ → E → W}
    (h : ScaleComparison U s R g Q) (ho : IsOpen U) {n : ℕ} (hn : (n : ℝ) < s) :
    ContDiffOn ℝ n g U := by
  induction n generalizing W g Q s R with
  | zero =>
    rw [Nat.cast_zero] at hn ⊢
    exact contDiffOn_zero.mpr (h.continuousOn hn)
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    have hs : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun _ hx ↦ (h.differentiableAt ho hs hx).differentiableWithinAt,
      by simp, ih (h.derivative ho hs) (by linarith)⟩

/-- Passing to the derivative repeatedly gives all integer orders
strictly below the approximation exponent. -/
theorem contDiffOn (h : ScaleComparison U s R f P) (ho : IsOpen U) {n : ℕ} (hn : (n : ℝ) < s) :
    ContDiffOn ℝ n f U := by
  cases n with
  | zero =>
    rw [Nat.cast_zero] at hn ⊢
    exact contDiffOn_zero.mpr (h.continuousOn hn)
  | succ n =>
    rw [Nat.cast_succ] at hn ⊢
    have hs : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun _ hx ↦ (h.differentiableAt ho hs hx).differentiableWithinAt,
      by simp, contDiffOn_aux (h.derivative ho hs) ho (by linarith)⟩

end ScaleComparison
end SmoothDynamics.RankOne
