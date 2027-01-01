/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.RapidFourier
import Mathlib.Tactic.Positivity

/-!
# Uniform Fourier decay in one variable

A continuous function supported in a compact rectangle need only be
smooth in its second variable. Bounds uniform in the first variable
give uniform decay of the Fourier transforms of the slices. The same
bound integrated over the first variable controls the diagonal
Fourier coefficient. There is no regularity assumption on mixed
derivatives.
-/

@[expose] public section

open MeasureTheory Function Filter Set Module
open scoped RealInnerProductSpace FourierTransform ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The cutoff has already been applied in both variables. -/
structure FourierSlices (a : E → E → ℂ) (K : Set E) : Prop where
  compact : IsCompact K
  continuous : Continuous (uncurry a)
  support : ∀ x y, a x y ≠ 0 → x ∈ K ∧ y ∈ K
  smooth : ∀ x, ContDiff ℝ ∞ (a x)
  bounds : ∀ n : ℕ, ∃ D : ℝ, ∀ x, ∀ y ∈ K, ‖iteratedFDeriv ℝ n (a x) y‖ ≤ D

namespace FourierSlices

variable {a : E → E → ℂ} {K : Set E} (h : FourierSlices a K)
include h

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem support_slice (x : E) : tsupport (a x) ⊆ K :=
  closure_minimal (fun y hy ↦ (h.support x y hy).2) h.compact.isClosed

theorem integral_bound (n : ℕ) :
    ∃ C : ℝ, ∀ x, (∫ y, ‖iteratedFDeriv ℝ n (a x) y‖) ≤ C := by
  obtain ⟨D, hd⟩ := h.bounds n
  refine ⟨D * volume.real K, fun x ↦ ?_⟩
  have he : ∀ y, y ∉ K → ‖iteratedFDeriv ℝ n (a x) y‖ = 0 := by
    intro y hy
    rw [norm_eq_zero]
    by_contra hn
    exact hy (h.support_slice x (tsupport_iteratedFDeriv_subset n (subset_tsupport _ hn)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (le_abs_self _).trans ?_
  exact norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun y ↦
    ‖iteratedFDeriv ℝ n (a x) y‖) h.compact.measure_lt_top
    (fun y hy ↦ by rw [norm_norm]; exact hd x y hy)

/-- Uniformity in the first variable comes from compact support and
the given bounds on the second-variable derivatives only. -/
theorem decay (n : ℕ) :
    ∃ C : ℝ, ∀ x ξ, ‖ξ‖ ^ n * ‖𝓕 (a x) ξ‖ ≤ C := by
  choose D hd using h.integral_bound
  let I := Finset.range (0 + 1) ×ˢ Finset.range (n + 1)
  refine ⟨(2 * Real.pi) ^ 0 * (2 * 0 + 2) ^ n * ∑ p ∈ I, D p.2, fun x ξ ↦ ?_⟩
  have hi : ∀ k j : ℕ, (k : ℕ∞) ≤ 0 → (j : ℕ∞) ≤ ⊤ →
      Integrable (fun y ↦ ‖y‖ ^ k * ‖iteratedFDeriv ℝ j (a x) y‖) := by
    intro k j hk _
    have hk' : k = 0 := by simpa using hk
    have hcomp : HasCompactSupport (a x) :=
      HasCompactSupport.of_support_subset_isCompact h.compact (fun y hy ↦ (h.support x y hy).2)
    have hc := (h.smooth x).continuous_iteratedFDeriv (m := j) (by simp)
    simpa [hk'] using (hc.integrable_of_hasCompactSupport (hcomp.iteratedFDeriv j)).norm
  have H := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := ⊤) (h.smooth x) hi
    (k := 0) (n := n) (by simp) le_top ξ
  rw [norm_iteratedFDeriv_zero] at H
  refine H.trans ?_
  simp only [Nat.cast_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have h0 : p.1 = 0 := by simpa using (Finset.mem_product.mp hp).1
  simpa only [h0, pow_zero, one_mul] using hd p.2 x

end FourierSlices

end SmoothDynamics.RankOne
