/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Campanato
import SmoothDynamics.RankOne.PatchMarkov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates from polynomial approximation

Common approximation constants give a common Lipschitz bound for the
remainders. At each integer order below the exponent the differentiated
error is bounded uniformly on a smaller ball. Comparing at a single fixed
scale with a Markov estimate then bounds all derivatives of the family.
-/

@[expose] public section

open Filter Metric Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

universe u v

variable {ι : Type*} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {s R C : ℝ} {N : ℕ}

namespace UniformScaleComparison

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {P : ι → E → ℝ → E → F}

/-- Error of order `s - n` on the ball obtained after `n` shrinks. -/
def ErrorBound (U : Set E) (s R : ℝ) (n : ℕ)
    (f : ι → E → F) (P : ι → E → ℝ → E → F) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R,
    ∀ y ∈ U ∩ ball x (r / 4 ^ n),
      ‖iteratedFDeriv ℝ n (f i - P i x r) y‖ ≤ A * r ^ (s - n)

private theorem error_zero (h : UniformScaleComparison U s R f P) :
    ErrorBound U s R 0 f P := by
  simpa only [ErrorBound, pow_zero, div_one, norm_iteratedFDeriv_zero, Pi.sub_apply,
    Nat.cast_zero, sub_zero] using h.error

variable [CompleteSpace F]

private theorem error_succ (h : UniformScaleComparison U s R f P) (ho : IsOpen U)
    {n : ℕ} (hn : (n : ℝ) + 1 < s)
    (ih : ErrorBound U (s - 1) (R / 4) n (fun i ↦ fderiv ℝ (f i))
      (fun i x r ↦ fderiv ℝ (P i x (4 * r)))) :
    ErrorBound U s R (n + 1) f P := by
  obtain ⟨A, ha, he⟩ := ih
  have hs : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨A, ha, fun i x hx r hr y hy ↦ ?_⟩
  have hr' : r / 4 ∈ Ioo (0 : ℝ) (R / 4) := by constructor <;> linarith [hr.1, hr.2]
  have hy' : y ∈ U ∩ ball x (r / 4 / 4 ^ n) := by
    rwa [div_div, ← pow_succ']
  have hb := he i x hx _ hr' y hy'
  dsimp only at hb
  rw [show 4 * (r / 4) = r by ring] at hb
  have hd : fderiv ℝ (f i - P i x r) =ᶠ[𝓝 y]
      fderiv ℝ (f i) - fderiv ℝ (P i x r) := by
    filter_upwards [ho.mem_nhds hy.1] with z hz
    exact fderiv_sub ((h.member i).differentiableAt ho hs hz)
      ((h.smooth i x hx r hr).differentiable (by simp) z)
  rw [← norm_iteratedFDeriv_fderiv, (hd.iteratedFDeriv ℝ n).eq_of_nhds,
    Nat.cast_succ, show s - ((n : ℝ) + 1) = s - 1 - n by ring]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr'.1.le (by linarith [hr.1]) (by linarith)) ha.le)

private theorem error_aux {W : Type (max u v)} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {g : ι → E → W} {Q : ι → E → ℝ → E → W}
    (h : UniformScaleComparison U s R g Q) (ho : IsOpen U) {n : ℕ} (hn : (n : ℝ) < s) :
    ErrorBound U s R n g Q := by
  induction n generalizing W g Q s R with
  | zero => exact h.error_zero
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hs : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact h.error_succ ho hn (ih (h.derivative ho hs) (by linarith))

/-- Differentiated approximation estimates, uniform in all three
parameters of family index, center and scale. -/
theorem error_bound (h : UniformScaleComparison U s R f P) (ho : IsOpen U)
    {n : ℕ} (hn : (n : ℝ) < s) : ErrorBound U s R n f P := by
  cases n with
  | zero => exact h.error_zero
  | succ n =>
    rw [Nat.cast_succ] at hn
    have hs : 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact h.error_succ ho hn (error_aux (h.derivative ho hs) ho (by linarith))

end UniformScaleComparison

namespace PatchApprox

variable {f : ι → E → ℝ} {P : ι → E → ℝ → E → ℝ}

/-- A single constant controls every Lipschitz remainder in the family. -/
theorem uniform_lipschitz_error (h : ∀ i, PatchApprox U s R C N (f i) (P i)) (hs : 1 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R,
      ∀ y ∈ U ∩ ball x (r / 4), ∀ z ∈ U ∩ ball x (r / 4),
        |(f i y - P i x r y) - (f i z - P i x r z)| ≤ A * r ^ (s - 1) * ‖y - z‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, zero_lt_one, fun i ↦ isEmptyElim i⟩
  simpa only [Real.norm_eq_abs] using (uniform_scaleComparison h (by linarith)).lipschitz_error hs

/-- Uniform boundedness of the values on the original approximation balls
gives a bound on the derivatives at every center. -/
theorem uniform_derivative (h : ∀ i, PatchApprox U s R C N (f i) (P i))
    (ho : IsOpen U) {n : ℕ} (hn : (n : ℝ) < s) {B : ℝ}
    (hb : ∀ i, ∀ x ∈ ⋃ y ∈ U, ball y R, |f i x| ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ i, ∀ x ∈ U, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ D := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, zero_lt_one, fun i ↦ isEmptyElim i⟩
  have hs := (Nat.cast_nonneg n).trans hn.le
  obtain ⟨A, hA, he⟩ := (uniform_scaleComparison h hs).error_bound ho hn
  obtain ⟨M, hM, hm⟩ := patch_markov E N n
  obtain ⟨j⟩ := hι
  have hR := (h j).radius
  have hC := (h j).nonneg
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hr' : r ∈ Ioo (0 : ℝ) R := ⟨hr, half_lt_self hR⟩
  let K := |B| + C * r ^ s
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨A * r ^ (s - n) + M * K / r ^ n, by positivity, ?_⟩
  intro i x hx
  have hp := (h i).polynomial x hx r hr'
  have hb' (z : E) (hz : z ∈ ball x r) : |P i x r z| ≤ K := by
    have hv := hb i z (mem_iUnion.mpr ⟨x, mem_iUnion.mpr
      ⟨hx, ball_subset_ball hr'.2.le hz⟩⟩)
    calc
      _ = |f i z - (f i z - P i x r z)| := by rw [sub_sub_cancel]
      _ ≤ |f i z| + |f i z - P i x r z| := abs_sub _ _
      _ ≤ K := add_le_add (hv.trans (le_abs_self B)) ((h i).error x hx r hr' z hz)
  have hd := he i x hx r hr' x ⟨hx, mem_ball_self (by positivity)⟩
  have ht := ((h i).contDiffOn ho hn).contDiffAt (ho.mem_nhds hx)
  rw [iteratedFDeriv_sub_apply ht (hp.smooth.contDiffAt.of_le (by simp))] at hd
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add hd (hm hp hr hK hb' x (mem_ball_self (half_pos hr))))

end PatchApprox

end SmoothDynamics.RankOne
