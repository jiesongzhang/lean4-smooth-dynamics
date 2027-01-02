/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CampanatoData
public import SmoothDynamics.RankOne.ScaleRegularity
import SmoothDynamics.RankOne.PatchMarkov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity from polynomial approximation

Approximants at neighboring centers and scales differ by a polynomial
of controlled size throughout their common ball. The interior Markov
estimate gives precisely the derivative bounds used in scale comparison.
This is the last step in the spanning plaques argument of §3.5.
-/

@[expose] public section

open Metric Set
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {s R C : ℝ} {N : ℕ} {f : E → ℝ} {P : E → ℝ → E → ℝ}

namespace PatchApprox

private theorem overlap_bound (h : PatchApprox U s R C N f P) (hs : 0 ≤ s)
    {x : E} (hx : x ∈ U) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) R)
    {y : E} (hy : y ∈ U ∩ ball x (r / 4)) :
    ∀ z ∈ ball y (r / 2), |(P x r - P y (r / 2)) z| ≤ (2 * C + 1) * r ^ s := by
  intro z hz
  have hz' : z ∈ ball x r := mem_ball.mpr ((dist_triangle z y x).trans_lt
    (by linarith [mem_ball.mp hz, mem_ball.mp hy.2, hr.1]))
  have hh : r / 2 ∈ Ioo (0 : ℝ) R := ⟨half_pos hr.1, (half_lt_self hr.1).trans hr.2⟩
  have he := (h.error y hy.1 _ hh z hz).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.1.le (half_lt_self hr.1).le hs) h.nonneg)
  calc
    _ = |(f z - P y (r / 2) z) - (f z - P x r z)| := by rw [Pi.sub_apply, sub_sub_sub_cancel_left]
    _ ≤ C * r ^ s + C * r ^ s := (abs_sub _ _).trans (add_le_add he (h.error x hx r hr z hz'))
    _ ≤ _ := by linarith only [Real.rpow_nonneg hr.1.le s]

/-- Markov's inequality supplies the comparisons on all overlaps.
The center set need not be open and the function need not be
continuous a priori. -/
theorem uniform_scaleComparison {ι : Type*} [Nonempty ι] {g : ι → E → ℝ}
    {Q : ι → E → ℝ → E → ℝ} (h : ∀ i, PatchApprox U s R C N (g i) (Q i)) (hs : 0 ≤ s) :
    UniformScaleComparison U s R g Q := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hc := (h i₀).nonneg
  refine ⟨(h i₀).radius, fun i x hx r hr ↦ ((h i).polynomial x hx r hr).smooth, ?_, ?_⟩
  · refine ⟨C + 1, by positivity, fun i x hx r hr y hy ↦ ?_⟩
    rw [Real.norm_eq_abs]
    exact ((h i).error x hx r hr y hy.2).trans
      (mul_le_mul_of_nonneg_right (by simp) (Real.rpow_nonneg hr.1.le _))
  · intro j
    obtain ⟨A, hA, ha⟩ := patch_markov E N j
    refine ⟨A * (2 * C + 1) * 2 ^ j, by positivity, ?_⟩
    intro i x hx r hr y hy z hz
    have hh : r / 2 ∈ Ioo (0 : ℝ) R := ⟨half_pos hr.1, (half_lt_self hr.1).trans hr.2⟩
    have hp := ((h i).polynomial x hx r hr).sub ((h i).polynomial y hy.1 _ hh)
    have hM : 0 ≤ (2 * C + 1) * r ^ s :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _)
    have hz' : z ∈ ball y (r / 2 / 2) := ball_subset_ball (by linarith [hr.1]) hz
    apply (ha hp hh.1 hM ((h i).overlap_bound hs hx hr hy) z hz').trans
    rw [Real.rpow_sub hr.1, Real.rpow_natCast, div_pow, div_div_eq_mul_div]
    exact le_of_eq (by ring)

/-- Markov's inequality supplies the comparisons on all overlaps.
The center set need not be open and the function need not be
continuous a priori. -/
theorem scaleComparison (h : PatchApprox U s R C N f P) (hs : 0 ≤ s) :
    ScaleComparison U s R f P := by
  exact (uniform_scaleComparison (g := fun _ : Unit ↦ f) (Q := fun _ ↦ P) (fun _ ↦ h) hs).member ()

/-- Lipschitz estimate for the remainder on the inner ball, used in
the next improvement of the approximation order. -/
theorem lipschitz_error (h : PatchApprox U s R C N f P) (hs : 1 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R,
      ∀ y ∈ U ∩ ball x (r / 4), ∀ z ∈ U ∩ ball x (r / 4),
        |(f y - P x r y) - (f z - P x r z)| ≤ A * r ^ (s - 1) * ‖y - z‖ := by
  simpa only [Real.norm_eq_abs] using (h.scaleComparison (by linarith)).lipschitz_error hs

/-- Approximation up to an error of order `s` implies regularity of
each integer order strictly below `s`. -/
theorem contDiffOn (h : PatchApprox U s R C N f P) (ho : IsOpen U) {n : ℕ}
    (hn : (n : ℝ) < s) : ContDiffOn ℝ n f U :=
  (h.scaleComparison ((Nat.cast_nonneg n).trans hn.le)).contDiffOn ho hn

end PatchApprox

/-- Polynomial approximation to arbitrarily high order implies smoothness.
The radius, degree bound and approximants may all depend on the order. -/
theorem smooth_of_patchApprox (ho : IsOpen U)
    (h : ∀ n : ℕ, ∃ (s R C : ℝ) (N : ℕ) (P : E → ℝ → E → ℝ),
      (n : ℝ) < s ∧ PatchApprox U s R C N f P) :
    ContDiffOn ℝ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  obtain ⟨_, _, _, _, _, hn, hp⟩ := h n
  exact hp.contDiffOn ho hn

end SmoothDynamics.RankOne
