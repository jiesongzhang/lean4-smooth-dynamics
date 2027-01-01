/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.LocalSlices
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# A local tensor criterion for smoothness

We work in any linear coordinates on the finite-dimensional tensor
space. Testing a tensor against the same linear functional in both
slots reduces the obstruction to the scalar identity. This is where
using two copies of the same marking matters.
-/

@[expose] public section

open Function Module Set
open scoped ContDiff TensorProduct

namespace SmoothDynamics.RankOne

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set E}

/-- Local slice bounds pass to a linear observable. -/
theorem LocalSlices.observe {a : E → E → V} (h : LocalSlices a U) (ho : IsOpen U)
    (L : V →L[ℝ] W) : LocalSlices (fun x ↦ L ∘ a x) U := by
  refine ⟨L.continuous.comp_continuousOn h.continuous,
    fun x hx ↦ L.contDiff.comp_contDiffOn (h.smooth x hx), fun n ↦ ?_⟩
  obtain ⟨C, hc⟩ := h.bounds n
  refine ⟨‖L‖ * C, fun x hx y hy ↦ ?_⟩
  rw [L.iteratedFDeriv_comp_left ((h.smooth x hx).contDiffAt (ho.mem_nhds hy)) (by simp)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hc x hx y hy) (norm_nonneg _))

/-- The identity also forces continuity of the scalar factor. If it is
nonzero somewhere, restriction to the corresponding slice recovers
the factor everywhere on the neighborhood. -/
theorem LocalSlices.factor_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {a b : E → E → ℝ} {f : E → ℝ} (ha : LocalSlices a U) (hb : LocalSlices b U)
    (hid : ∀ x ∈ U, ∀ y ∈ U, f x * f y = a x y - b y x) : ContinuousOn f U := by
  by_cases h : ∀ x ∈ U, f x = 0
  · exact continuousOn_const.congr h
  push Not at h
  obtain ⟨y, hy, hne⟩ := h
  have h1 : ContinuousOn (fun x ↦ a x y) U :=
    ha.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx ↦ ⟨hx, hy⟩)
  have h2 : ContinuousOn (fun x ↦ b y x) U := (hb.smooth y hy).continuousOn
  refine ((h1.sub h2).div_const (f y)).congr fun x hx ↦ ?_
  exact (eq_div_iff hne).mpr (hid x hx y hy)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A real scalar product identity can be complexified for Fourier
analysis and restricted back to the real axis. -/
theorem real_smooth_of_two_copies {f : E → ℝ} {a b : E → E → ℝ} (ho : IsOpen U)
    (ha : LocalSlices a U) (hb : LocalSlices b U)
    (hid : ∀ x ∈ U, ∀ y ∈ U, f x * f y = a x y - b y x) :
    ContDiffOn ℝ ∞ f U := by
  have hc := ha.factor_continuous hb hid
  have hs := smoothOn_of_two_copies ho (ha.observe ho Complex.ofRealCLM)
    (hb.observe ho Complex.ofRealCLM) (Complex.ofRealCLM.continuous.comp_continuousOn hc)
    (fun x hx y hy ↦ by
      change (f x : ℂ) * (f y : ℂ) = ↑(a x y) - ↑(b y x)
      rw [← Complex.ofReal_mul, hid x hx y hy, Complex.ofReal_sub])
  exact Complex.reCLM.contDiff.comp_contDiffOn hs

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] in
/-- Test both factors of the tensor against one linear observable. -/
theorem tensor_square_observable (q : (V ⊗[ℝ] V) ≃ₗ[ℝ] W) (L : V →L[ℝ] ℝ) :
    ∃ F : W →L[ℝ] ℝ, ∀ v w : V, F (q (v ⊗ₜ[ℝ] w)) = L v * L w := by
  let l := (LinearMap.mul ℝ ℝ).compl₁₂ L.toLinearMap L.toLinearMap
  refine ⟨((TensorProduct.lift l).comp q.symm.toLinearMap).toContinuousLinearMap, fun v w ↦ ?_⟩
  change TensorProduct.lift l (q.symm (q (v ⊗ₜ[ℝ] w))) = _
  rw [q.symm_apply_apply, TensorProduct.lift.tmul]
  rfl


/-- The local analytic obstruction of Section 7.3. In the unflipped
notation of the paper, the second function here is `(y, x) ↦ b(x, y)`. -/
theorem smooth_of_tensor_square {p : E → V} {a b : E → E → W}
    (q : (V ⊗[ℝ] V) ≃ₗ[ℝ] W) (ho : IsOpen U)
    (ha : LocalSlices a U) (hb : LocalSlices b U)
    (hid : ∀ x ∈ U, ∀ y ∈ U, q (p x ⊗ₜ[ℝ] p y) = a x y - b y x) :
    ContDiffOn ℝ ∞ p U := by
  have hl (L : V →L[ℝ] ℝ) : ContDiffOn ℝ ∞ (L ∘ p) U := by
    obtain ⟨F, he⟩ := tensor_square_observable q L
    apply real_smooth_of_two_copies ho (ha.observe ho F) (hb.observe ho F)
    intro x hx y hy
    rw [comp_apply, comp_apply, ← he, hid x hx y hy, map_sub]
    rfl
  let c := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  have hc : ContDiffOn ℝ ∞ (c ∘ p) U := by
    apply contDiffOn_pi.mpr
    intro i
    exact hl ((ContinuousLinearMap.proj i).comp c.toContinuousLinearMap)
  have he : c.symm ∘ (c ∘ p) = p := funext fun x ↦ c.symm_apply_apply (p x)
  rw [← he]
  exact c.symm.contDiff.comp_contDiffOn hc

end SmoothDynamics.RankOne
