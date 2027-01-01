/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Radius estimates for spectral subspaces

The spectrum is taken over the complex numbers. The estimates needed for
Taylor convergence and naturality are estimates for real operator powers.
We include the zero-dimensional spectral subspace.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A nonzero finite-dimensional space has an eigenvector realizing
the Gelfand radius, regardless of diagonalizability. -/
theorem exists_at_radius [FiniteDimensional ℂ W] [Nontrivial W] (T : W →L[ℂ] W) :
    ∃ z : ℂ, ∃ x : W, x ≠ 0 ∧ T x = z • x ∧ ‖z‖ = gelfandRadius T := by
  let : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  obtain ⟨z, hz, hr⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
  let e : (W →ₗ[ℂ] W) ≃ₐ[ℂ] (W →L[ℂ] W) := Module.End.toContinuousLinearMap (𝕜 := ℂ) W
  have hmem : z ∈ spectrum ℂ (e.symm T) := by
    rw [AlgEquiv.spectrum_eq e.symm T]
    exact hz
  obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hmem).exists_hasEigenvector
  refine ⟨z, x, hx.2, hx.apply_eq_smul, ?_⟩
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hr
  have h := congrArg ENNReal.toReal hr
  rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal (gelfandRadius_nonneg T)] at h
  exact h

variable [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

/-- The radius does not change when a complex operator is viewed as real. -/
theorem radius_real (T : W →L[ℂ] W) :
    gelfandRadius (T.restrictScalars ℝ) = gelfandRadius T := by
  apply gelfandRadius_eq_of_norm_pow_eq
  intro n
  have h : (T.restrictScalars ℝ) ^ n = (T ^ n).restrictScalars ℝ := by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun ih (T x)
  rw [h, ContinuousLinearMap.norm_restrictScalars]

variable [FiniteDimensional ℂ W] {r : ℝ}

/-- The discarded space includes the boundary of the spectral disk. -/
theorem fast_radius (T : W →L[ℂ] W) (hr : 0 ≤ r)
    (h : ∀ z : ℂ, ∀ x : W, x ≠ 0 → T x = z • x → ‖z‖ ≤ r) :
    gelfandRadius (T.restrictScalars ℝ) ≤ r := by
  rw [radius_real]
  rcases subsingleton_or_nontrivial W with hs | hn
  · have hz : T = 0 := ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hz, gelfandRadius_zero]
    exact hr
  obtain ⟨z, x, hx, he, hz⟩ := exists_at_radius T
  exact hz.symm.trans_le (h z x hx he)

/-- On the retained space inversion places the entire spectrum strictly
inside the reciprocal disk. -/
theorem slow_inverse_radius (T : W ≃L[ℂ] W)
    (h : ∀ z : ℂ, ∀ x : W, x ≠ 0 → T x = z • x → r < ‖z‖) :
    gelfandRadius (T.symm.toContinuousLinearMap.restrictScalars ℝ) * r < 1 := by
  rw [radius_real]
  rcases subsingleton_or_nontrivial W with hs | hn
  · have hz : T.symm.toContinuousLinearMap = 0 :=
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hz, gelfandRadius_zero, zero_mul]
    exact zero_lt_one
  obtain ⟨z, x, hx, he, hz⟩ := exists_at_radius T.symm.toContinuousLinearMap
  change T.symm x = z • x at he
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at he
    exact hx (T.symm.injective (he.trans (map_zero T.symm).symm))
  have h₁ : x = z • T x := by
    simpa only [T.apply_symm_apply, map_smul] using congrArg T he
  have h₂ : T x = z⁻¹ • x := by
    calc
      T x = z⁻¹ • z • T x := by rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
      _ = z⁻¹ • x := congrArg (fun y : W ↦ z⁻¹ • y) h₁.symm
  have h₃ := h z⁻¹ x hx h₂
  rw [norm_inv, ← one_div] at h₃
  rw [← hz, mul_comm]
  exact (lt_div_iff₀ (norm_pos_iff.mpr hz0)).mp h₃

end SmoothDynamics.RankOne
