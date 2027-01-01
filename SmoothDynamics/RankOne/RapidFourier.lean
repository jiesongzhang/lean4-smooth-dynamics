/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering smoothness from the diagonal Fourier estimate

Polynomial bounds of every order imply integrability of all moments.
Fourier inversion then recovers smoothness without any prior
differentiability of the given function.
-/

@[expose] public section

open MeasureTheory Function Filter Set Module
open scoped RealInnerProductSpace FourierTransform ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Bounds for all frequency weights, including order zero. -/
def RapidFourier (f : E → ℂ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ ξ, ‖ξ‖ ^ n * ‖𝓕 f ξ‖ ≤ C

variable {f : E → ℂ}

theorem RapidFourier.moments (hr : RapidFourier f) (hi : Integrable f) (k : ℕ) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ k * ‖𝓕 f ξ‖) := by
  let d := finrank ℝ E + 1
  have hd : (finrank ℝ E : ℝ) < (d : ℝ) := by simp [d]
  obtain ⟨A, ha⟩ := hr k
  obtain ⟨B, hb⟩ := hr (d + k)
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  refine ((integrable_one_add_norm (μ := (volume : Measure E)) hd).const_mul
    (2 ^ (d - 1) * (A + B))).mono'
      (((continuous_norm.pow k).mul hc.norm).aestronglyMeasurable) ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg ξ) d)
    (by positivity : 0 ≤ ‖ξ‖ ^ k * ‖𝓕 f ξ‖)).trans ?_
  rw [mul_assoc, add_mul, one_pow, one_mul, ← mul_assoc (‖ξ‖ ^ d), ← pow_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (ha ξ) (hb ξ)) (by positivity)

/-- Integrability of every moment allows Fourier inversion to be
differentiated to every order. -/
theorem RapidFourier.smooth (hr : RapidFourier f) (hi : Integrable f) (hc : Continuous f) :
    ContDiff ℝ ∞ f := by
  have h0 : Integrable (𝓕 f) := by
    apply (integrable_norm_iff (f := 𝓕 f) _).mp
    · simpa using hr.moments hi 0
    · have h : Continuous (𝓕 f) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hi
      exact h.aestronglyMeasurable
  have hs : ContDiff ℝ ∞ (𝓕 (𝓕 f)) :=
    Real.contDiff_fourier (N := ⊤) fun k _ ↦ hr.moments hi k
  have he : f = (𝓕 (𝓕 f)) ∘ (fun x : E ↦ -x) := by
    funext x
    exact (congrFun (hc.fourierInv_fourier_eq hi h0) x).symm.trans
      (Real.fourierInv_eq_fourier_neg _ _)
  exact he.symm ▸ hs.comp contDiff_id.neg

end SmoothDynamics.RankOne
