/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing smooth approximants on overlapping balls

An approximation of order `s > 1` gains a Lipschitz bound for the
remainder if the first derivative of the change of approximants is
controlled. To compare two points, pass to a ball of half the radius
centered at the first point until the radius is comparable with
their distance. This argument uses no derivatives of the limit.

We retain bounds on all higher differences since the same argument
will be applied to successive derivatives.
-/

@[expose] public section

open Metric Set
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A family of approximants on moving balls. Differences between
successive scales are tested only near the smaller center. -/
structure ScaleComparison (U : Set E) (s R : ℝ) (f : E → F) (P : E → ℝ → E → F) :
    Prop where
  radius : 0 < R
  smooth : ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R, ContDiff ℝ ∞ (P x r)
  error : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R, ∀ y ∈ U ∩ ball x r,
    ‖f y - P x r y‖ ≤ C * r ^ s
  overlap : ∀ j : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R,
    ∀ y ∈ U ∩ ball x (r / 4), ∀ z ∈ ball y (r / 8),
      ‖iteratedFDeriv ℝ j (P x r - P y (r / 2)) z‖ ≤ M * r ^ (s - j)

/-- Common constants for a family of scale comparisons. The center, the
scale and the family index may all vary independently. -/
structure UniformScaleComparison {ι : Type*} (U : Set E) (s R : ℝ) (f : ι → E → F)
    (P : ι → E → ℝ → E → F) :
    Prop where
  radius : 0 < R
  smooth : ∀ i, ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R, ContDiff ℝ ∞ (P i x r)
  error : ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R, ∀ y ∈ U ∩ ball x r,
    ‖f i y - P i x r y‖ ≤ C * r ^ s
  overlap : ∀ j : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ i, ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R,
    ∀ y ∈ U ∩ ball x (r / 4), ∀ z ∈ ball y (r / 8),
      ‖iteratedFDeriv ℝ j (P i x r - P i y (r / 2)) z‖ ≤ M * r ^ (s - j)

variable {ι : Type*} {U : Set E} {s R : ℝ}

/-- Pass to one member of a family without changing the estimates. -/
theorem UniformScaleComparison.member {f : ι → E → F} {P : ι → E → ℝ → E → F}
    (h : UniformScaleComparison U s R f P) (i : ι) : ScaleComparison U s R (f i) (P i) := by
  obtain ⟨C, hc, he⟩ := h.error
  refine ⟨h.radius, h.smooth i, ⟨C, hc, he i⟩, fun j ↦ ?_⟩
  obtain ⟨M, hm, hd⟩ := h.overlap j
  exact ⟨M, hm, hd i⟩

/-- Regard one comparison as a constant family. -/
theorem ScaleComparison.singleton {f : E → F} {P : E → ℝ → E → F}
    (h : ScaleComparison U s R f P) :
    UniformScaleComparison U s R (fun _ : Unit ↦ f) (fun _ ↦ P) := by
  obtain ⟨C, hc, he⟩ := h.error
  refine ⟨h.radius, fun _ ↦ h.smooth, ⟨C, hc, fun _ ↦ he⟩, fun j ↦ ?_⟩
  obtain ⟨M, hm, hd⟩ := h.overlap j
  exact ⟨M, hm, fun _ ↦ hd⟩

namespace UniformScaleComparison

variable {f : ι → E → F} {P : ι → E → ℝ → E → F}

omit [NormedSpace ℝ F] in
private theorem remainder_large_step {r A C d : ℝ} {v w : F} (hr : 0 < r)
    (hc : 0 < C) (ha : 16 * C ≤ A) (hd : r ≤ 8 * d)
    (hv : ‖v‖ ≤ C * r ^ s) (hw : ‖w‖ ≤ C * r ^ s) :
    ‖v - w‖ ≤ A * r ^ (s - 1) * d := by
  calc
    _ ≤ C * r ^ s + C * r ^ s := (norm_sub_le _ _).trans (add_le_add hv hw)
    _ = 16 * C * r ^ (s - 1) * (r / 8) := by
      rw [show r ^ s = r ^ (s - 1) * r by rw [← Real.rpow_add_one hr.ne', sub_add_cancel]]
      ring
    _ ≤ A * r ^ (s - 1) * d :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) (by linarith)
        (by positivity) (mul_nonneg (by linarith) (by positivity))

omit [NormedSpace ℝ F] in
private theorem remainder_small_step {r A M d : ℝ} {u v w : F} (hr : 0 < r)
    (ha : M ≤ A * (1 - (1 / 2 : ℝ) ^ (s - 1))) (hd : 0 ≤ d)
    (he : u = v - w) (hv : ‖v‖ ≤ A * (r / 2) ^ (s - 1) * d)
    (hw : ‖w‖ ≤ M * r ^ (s - 1) * d) :
    ‖u‖ ≤ A * r ^ (s - 1) * d := by
  rw [he]
  calc
    _ ≤ A * (r / 2) ^ (s - 1) * d + M * r ^ (s - 1) * d :=
      (norm_sub_le _ _).trans (add_le_add hv hw)
    _ ≤ A * (r / 2) ^ (s - 1) * d +
        A * (1 - (1 / 2 : ℝ) ^ (s - 1)) * r ^ (s - 1) * d :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ha (by positivity)) hd)
    _ = _ := by
      rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
      ring

/-- The error is Lipschitz on the inner ball, with the scale expected
after differentiating once. The domain of centers need not be open. -/
theorem lipschitz_error (h : UniformScaleComparison U s R f P) (hs : 1 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R,
      ∀ y ∈ U ∩ ball x (r / 4), ∀ z ∈ U ∩ ball x (r / 4),
        ‖(f i y - P i x r y) - (f i z - P i x r z)‖ ≤ A * r ^ (s - 1) * ‖y - z‖ := by
  obtain ⟨C, hc, he⟩ := h.error
  obtain ⟨M, _, hd⟩ := h.overlap 1
  have ht : 0 < 1 - (1 / 2 : ℝ) ^ (s - 1) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hs))
  let A := max (16 * C) (M / (1 - (1 / 2 : ℝ) ^ (s - 1)))
  have hA : 16 * C ≤ A := le_max_left _ _
  have hM : M ≤ A * (1 - (1 / 2 : ℝ) ^ (s - 1)) :=
    (div_le_iff₀ ht).mp (le_max_right _ _)
  refine ⟨A, lt_of_lt_of_le (by positivity) hA, ?_⟩
  rintro i x hx r ⟨hr, hr'⟩ y hy z hz
  by_cases hyz : y = z
  · simp [hyz]
  have hp : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < 8 * ‖y - z‖ / r by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  replace hn := (lt_div_iff₀ hr).mp hn
  induction n generalizing x r with
  | zero =>
    have hl : r ≤ 8 * ‖y - z‖ := by simpa using hn.le
    have hsub : ball x (r / 4) ⊆ ball x r := ball_subset_ball (by linarith)
    exact remainder_large_step hr hc hA hl (he i x hx r ⟨hr, hr'⟩ y ⟨hy.1, hsub hy.2⟩)
      (he i x hx r ⟨hr, hr'⟩ z ⟨hz.1, hsub hz.2⟩)
  | succ n ih =>
    by_cases hl : r ≤ 8 * ‖y - z‖
    · have hsub : ball x (r / 4) ⊆ ball x r := ball_subset_ball (by linarith)
      exact remainder_large_step hr hc hA hl (he i x hx r ⟨hr, hr'⟩ y ⟨hy.1, hsub hy.2⟩)
        (he i x hx r ⟨hr, hr'⟩ z ⟨hz.1, hsub hz.2⟩)
    have hz' : z ∈ ball y (r / 8) := by
      rw [mem_ball, dist_comm, dist_eq_norm]
      linarith
    have hy' : y ∈ ball y (r / 8) := mem_ball_self (by positivity)
    have hhalf : r / 2 ∈ Ioo (0 : ℝ) R := ⟨by positivity, by linarith⟩
    have hh : (1 / 2 : ℝ) ^ n * (r / 2) < 8 * ‖y - z‖ := by
      rw [pow_succ] at hn
      linarith
    have hr₄ : r / 2 / 4 = r / 8 := by ring
    have hv := ih y hy.1 (r / 2) hhalf.1 hhalf.2 ⟨hy.1, hr₄.symm ▸ hy'⟩
      ⟨hz.1, hr₄.symm ▸ hz'⟩ hh
    have hsm := (h.smooth i x hx r ⟨hr, hr'⟩).sub (h.smooth i y hy.1 _ hhalf)
    have hb : ∀ t ∈ ball y (r / 8),
        ‖fderiv ℝ (P i x r - P i y (r / 2)) t‖ ≤ M * r ^ (s - 1) := by
      intro t ht
      simpa only [norm_iteratedFDeriv_one, Nat.cast_one] using hd i x hx r ⟨hr, hr'⟩ y hy t ht
    have hw := (convex_ball y (r / 8)).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ ↦ (hsm.differentiable (by simp)) t) hb hz' hy'
    refine remainder_small_step hr hM hp.le ?_ hv hw
    abel

end UniformScaleComparison

namespace ScaleComparison

variable {f : E → F} {P : E → ℝ → E → F}

/-- The error is Lipschitz on the inner ball, with the scale expected
after differentiating once. The domain of centers need not be open. -/
theorem lipschitz_error (h : ScaleComparison U s R f P) (hs : 1 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R,
      ∀ y ∈ U ∩ ball x (r / 4), ∀ z ∈ U ∩ ball x (r / 4),
        ‖(f y - P x r y) - (f z - P x r z)‖ ≤ A * r ^ (s - 1) * ‖y - z‖ := by
  obtain ⟨A, ha, he⟩ := h.singleton.lipschitz_error hs
  exact ⟨A, ha, he ()⟩

end ScaleComparison
end SmoothDynamics.RankOne
