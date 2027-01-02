/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Fitting
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring

/-!
# Separating character moduli by a real projection

The quadratic with roots a given complex number and its conjugate has real
coefficients. Its Fitting kernel gives an invariant real projection which
fixes the specified eigenrows and annihilates rows of different modulus.
All such projections commute, so we can later combine different cuts.
-/

@[expose] public section

open scoped ComplexConjugate

namespace SmoothDynamics.RankOne.Coarse

variable {Γ Z : Type*} [CommGroup Γ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Γ →* (Z ≃L[ℝ] Z)} {P Q : Module.End ℝ Z}

/-- An idempotent commuting with every linear map that intertwines the action. -/
structure CentralProjection (A : Γ →* (Z ≃L[ℝ] Z)) (P : Module.End ℝ Z) : Prop where
  idem : IsIdempotentElem P
  central : ∀ T : Module.End ℝ Z, (∀ g z, T (A g z) = A g (T z)) → Commute P T

namespace CentralProjection

theorem equivariant (h : CentralProjection A P) (g : Γ) (z : Z) : P (A g z) = A g (P z) := by
  have hc : Commute P (A g).toLinearEquiv.toLinearMap := by
    apply h.central
    intro a y
    have he : A g * A a = A a * A g := by rw [← map_mul, ← map_mul, mul_comm]
    exact congrArg (fun B : Z ≃L[ℝ] Z ↦ B y) he
  exact LinearMap.congr_fun hc.eq z

theorem commute (h : CentralProjection A P) (h' : CentralProjection A Q) : Commute P Q :=
  h.central Q h'.equivariant

theorem one : CentralProjection A 1 := by
  exact ⟨IsIdempotentElem.one, fun T _ ↦ Commute.one_left T⟩

theorem compl (h : CentralProjection A P) : CentralProjection A (1 - P) := by
  refine ⟨?_, fun T hT ↦ (Commute.one_left T).sub_left (h.central T hT)⟩
  change (1 - P) * (1 - P) = 1 - P
  rw [sub_mul, one_mul, mul_sub, mul_one, h.idem.eq, sub_self, sub_zero]

theorem mul (h : CentralProjection A P) (h' : CentralProjection A Q) :
    CentralProjection A (P * Q) := by
  refine ⟨?_, fun T hT ↦ (h.central T hT).mul_left (h'.central T hT)⟩
  change P * Q * (P * Q) = P * Q
  rw [mul_assoc, ← mul_assoc Q, (h'.commute h).eq, mul_assoc P Q, h'.idem.eq,
    ← mul_assoc, h.idem.eq]

end CentralProjection

private theorem commute_projection {T B : Module.End ℝ Z} (hc : Commute B T)
    (hd : IsCompl (LinearMap.ker T) (LinearMap.range T)) :
    Commute ((LinearMap.ker T).projection _ hd) B := by
  let P := (LinearMap.ker T).projection _ hd
  change P * B = B * P
  apply LinearMap.ext
  intro z
  have hm : z - P z ∈ LinearMap.range T := by
    have h := Submodule.projection_apply_mem hd.symm z
    rw [Submodule.projection_eq_self_sub_projection hd] at h
    exact h
  have hi : B (z - P z) ∈ LinearMap.range T := by
    obtain ⟨u, hu⟩ := hm
    exact ⟨B u, (LinearMap.congr_fun hc.eq u).symm.trans (congrArg B hu)⟩
  have hk : B (P z) ∈ LinearMap.ker T := by
    have hz : T (P z) = 0 := Submodule.projection_apply_mem hd z
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp, hz, map_zero]
  have he := Submodule.projection_apply_of_mem_right hd hi
  rw [map_sub, map_sub, Submodule.projection_apply_of_mem_left hd hk] at he
  exact sub_eq_zero.mp he

private theorem kernel_projection [FiniteDimensional ℝ Z] (T : Module.End ℝ Z) :
    ∃ P : Module.End ℝ Z, IsIdempotentElem P ∧
      (∀ B, Commute B T → Commute P B) ∧
      (∀ f : Z →L[ℝ] ℂ, (∀ z, f (T z) = 0) → ∀ z, f (P z) = f z) ∧
      ∀ (f : Z →L[ℝ] ℂ) (c : ℂ), c ≠ 0 →
        (∀ z, f (T z) = c * f z) → ∀ z, f (P z) = 0 := by
  let n := Module.finrank ℝ Z
  have hd : IsCompl (LinearMap.ker (T ^ n)) (LinearMap.range (T ^ n)) := by
    have h := (fitting_isCompl (T + 1)).symm
    rw [fittingImage, fittingKernel, add_sub_cancel_right] at h
    exact h
  let P := (LinearMap.ker (T ^ n)).projection _ hd
  refine ⟨P, Submodule.isIdempotentElem_projection hd, fun B hc ↦
    commute_projection (hc.pow_right n) hd, ?_, ?_⟩
  · intro f hf z
    have hm : z - P z ∈ fittingImage (T + 1) := by
      have h := Submodule.projection_apply_mem hd.symm z
      rw [Submodule.projection_eq_self_sub_projection hd] at h
      rw [fittingImage, add_sub_cancel_right]
      exact h
    obtain ⟨y, hy⟩ := (fittingImage_bijective (T + 1)).surjective ⟨_, hm⟩
    have he : (T + 1 - 1) (y : Z) = z - P z :=
      congrArg (fun v : fittingImage (T + 1) ↦ (v : Z)) hy
    rw [add_sub_cancel_right] at he
    exact (sub_eq_zero.mp (show f z - f (P z) = 0 by rw [← map_sub, ← he, hf])).symm
  · intro f c hc hf z
    have hz : (T ^ n) (P z) = 0 := Submodule.projection_apply_mem hd z
    have hp (d : ℕ) : f ((T ^ d) (P z)) = c ^ d * f (P z) := by
      induction d with
      | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_mul]
      | succ d ih => rw [pow_succ', mul_apply_eq_comp, hf, ih, pow_succ', mul_assoc]
    have h := hp n
    rw [hz, map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero n hc)

private noncomputable def realQuadratic (B : Module.End ℝ Z) (μ : ℂ) : Module.End ℝ Z :=
  B * B - (2 * μ.re) • B + Complex.normSq μ • (1 : Module.End ℝ Z)

private theorem quadratic_eval (B : Module.End ℝ Z) (μ c : ℂ) (f : Z →L[ℝ] ℂ)
    (hf : ∀ z, f (B z) = c * f z) (z : Z) :
    f (realQuadratic B μ z) = ((c - μ) * (c - conj μ)) * f z := by
  simp only [realQuadratic, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, mul_apply_eq_comp, map_add, map_sub, map_smul, hf, Complex.real_smul]
  rw [← Complex.add_conj, ← Complex.mul_conj]
  ring

/-- A real central projection distinguishing two eigenvalues of a
single generator by their moduli. -/
theorem exists_modulus_cut [FiniteDimensional ℝ Z] (A : Γ →* (Z ≃L[ℝ] Z)) (g : Γ)
    (μ : ℂ) :
    ∃ P : Module.End ℝ Z, CentralProjection A P ∧
      (∀ f : Z →L[ℝ] ℂ, (∀ z, f (A g z) = μ * f z) → ∀ z, f (P z) = f z) ∧
      ∀ (c : ℂ), ‖c‖ ≠ ‖μ‖ → ∀ f : Z →L[ℝ] ℂ,
        (∀ z, f (A g z) = c * f z) → ∀ z, f (P z) = 0 := by
  let B := (A g).toLinearEquiv.toLinearMap
  obtain ⟨P, hp, hcentral, hfix, hkill⟩ := kernel_projection (realQuadratic B μ)
  refine ⟨P, ⟨hp, ?_⟩, ?_, ?_⟩
  · intro T hT
    apply hcentral
    have h : Commute T B := LinearMap.ext (hT g)
    change T * realQuadratic B μ = realQuadratic B μ * T
    rw [realQuadratic, mul_add, add_mul, mul_sub, sub_mul, (h.mul_right h).eq,
      mul_smul_comm, smul_mul_assoc, h.eq, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · intro f hf
    apply hfix
    intro z
    rw [quadratic_eval B μ μ f hf, sub_self, zero_mul, zero_mul]
  · intro c hne f hf
    have h₁ : c ≠ μ := fun he ↦ hne (by rw [he])
    have h₂ : c ≠ conj μ := fun he ↦ hne (by rw [he, Complex.norm_conj])
    exact hkill f _ (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))
      (quadratic_eval B μ c f hf)

end SmoothDynamics.RankOne.Coarse
