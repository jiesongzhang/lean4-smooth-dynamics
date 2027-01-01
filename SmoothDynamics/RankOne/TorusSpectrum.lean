/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ContractingVector
import Mathlib.Tactic.Choose

/-!
# A contracting direction for a toral automorphism

A lift of a toral automorphism preserves the period lattice in both
directions. In coordinates, the inverse matrix has integral determinant,
so the forward determinant has modulus at most one. The spectral
criterion then supplies a contracting vector whenever the complex
spectrum misses the unit circle.
-/

@[expose] public section

open Function

namespace SmoothDynamics.RankOne

variable {d Y : Type*}

private theorem integer_det [Finite d] {B : Module.End ℝ (d → ℝ)}
    (h : ∀ x : d → ℝ, (∀ i, ∃ z : ℤ, x i = z) → ∀ i, ∃ z : ℤ, B x i = z) :
    ∃ z : ℤ, LinearMap.det B = z := by
  classical
  let _ := Fintype.ofFinite d
  have hem (i j : d) : ∃ z : ℤ, LinearMap.toMatrix' B i j = z := by
    rw [LinearMap.toMatrix'_apply]
    apply h
    intro k
    by_cases he : k = j
    · subst k
      exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_eq_of_ne he]⟩
  choose a ha using hem
  let M := Matrix.of a
  have hm : LinearMap.toMatrix' B = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    exact ha i j
  refine ⟨M.det, ?_⟩
  rw [← LinearMap.det_toMatrix', hm, ← RingHom.map_det]
  rfl

private theorem det_le_one [Finite d] {A B : Module.End ℝ (d → ℝ)} (h : A * B = 1)
    (hi : ∀ x : d → ℝ, (∀ i, ∃ z : ℤ, x i = z) → ∀ i, ∃ z : ℤ, A x i = z) :
    ‖LinearMap.det B‖ ≤ 1 := by
  obtain ⟨z, hz⟩ := integer_det hi
  have hm : LinearMap.det A * LinearMap.det B = 1 := by
    rw [← map_mul, h, map_one]
  have hn : z ≠ 0 := by
    intro he
    rw [hz, he, Int.cast_zero, zero_mul] at hm
    exact zero_ne_one hm
  have ha : 1 ≤ ‖LinearMap.det A‖ := by
    rw [hz, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hn
  refine (le_mul_of_one_le_left (norm_nonneg _) ha).trans_eq ?_
  rw [← norm_mul, hm, norm_one]

variable [Fintype d] [Nonempty d] {T : (d → ℝ) ≃L[ℝ] (d → ℝ)} {p : (d → ℝ) → Y} {A : Y → Y}

/-- For the torus it is enough to know the periods of the origin,
equivariance, and injectivity of the induced map. -/
theorem torus_contracting (hT : Semiconj p T A) (ha : Injective A)
    (hper : ∀ x, p x = p 0 ↔ ∀ i, ∃ z : ℤ, x i = z)
    (hgap : OffUnitCircle T.toLinearEquiv.toLinearMap) : HasContractingVector T := by
  have hi : T.symm.toLinearEquiv.toLinearMap * T.toLinearEquiv.toLinearMap = 1 := by
    apply LinearMap.ext
    exact T.symm_apply_apply
  apply contracting_of_det_le_one hi hgap
  apply det_le_one hi
  intro x hx
  change ∀ i, ∃ z : ℤ, T.symm x i = z
  apply (hper _).mp
  apply ha
  rw [← hT, ← hT, T.apply_symm_apply, map_zero]
  exact (hper x).mpr hx

/-- Every hyperbolic toral automorphism in positive dimension contracts
a nonzero vector in each direction. -/
theorem torus_contracting_both [TopologicalSpace Y] {B : Y ≃ₜ Y}
    (hT : Semiconj p T B) (hper : ∀ x, p x = p 0 ↔ ∀ i, ∃ z : ℤ, x i = z)
    (hgap : OffUnitCircle T.toLinearEquiv.toLinearMap) :
    HasContractingVector T ∧ HasContractingVector T.symm := by
  have hi : T.toLinearEquiv.toLinearMap * T.symm.toLinearEquiv.toLinearMap = 1 := by
    apply LinearMap.ext
    exact T.apply_symm_apply
  exact ⟨torus_contracting hT B.injective hper hgap,
    torus_contracting (hT.inverses_right T.apply_symm_apply B.symm_apply_apply)
      B.symm.injective hper (hgap.inverse hi)⟩

end SmoothDynamics.RankOne
