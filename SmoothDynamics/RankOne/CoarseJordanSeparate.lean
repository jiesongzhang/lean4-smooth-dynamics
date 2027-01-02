/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseJordanCut
import Mathlib.Data.Set.Finite.Basic

/-!
# Combining real projections for finite families of characters

Different pairs of characters can be separated using different elements
of the action. The resulting commuting real projections can be multiplied
and complemented while preserving the prescribed values on the rows.
-/

@[expose] public section

open Set

namespace SmoothDynamics.RankOne.Coarse

variable {Γ Z : Type*} [CommGroup Γ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Γ →* (Z ≃L[ℝ] Z)} {S T : Set (Γ →* ℂ)}

/-- Common left eigenvector equation. Zero is allowed. -/
def Eigenrow (A : Γ →* (Z ≃L[ℝ] Z)) (χ : Γ →* ℂ) (f : Z →L[ℝ] ℂ) : Prop :=
  ∀ g z, f (A g z) = χ g * f z

/-- A real projection that keeps the rows in the first set and kills
the rows in the second. -/
def SeparatesRows (A : Γ →* (Z ≃L[ℝ] Z)) (S T : Set (Γ →* ℂ)) : Prop :=
  ∃ P : Module.End ℝ Z, CentralProjection A P ∧
    (∀ χ ∈ S, ∀ f, Eigenrow A χ f → ∀ z, f (P z) = f z) ∧
    ∀ ψ ∈ T, ∀ f, Eigenrow A ψ f → ∀ z, f (P z) = 0

namespace SeparatesRows

theorem symm (h : SeparatesRows A S T) : SeparatesRows A T S := by
  obtain ⟨P, hp, hs, ht⟩ := h
  refine ⟨1 - P, hp.compl, fun χ hχ f hf z ↦ ?_, fun ψ hψ f hf z ↦ ?_⟩
  · rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, ht χ hχ f hf, sub_zero]
  · rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, hs ψ hψ f hf, sub_self]

private theorem finite_right (ht : T.Finite)
    (h : ∀ ψ ∈ T, SeparatesRows A S {ψ}) : SeparatesRows A S T := by
  classical
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨1, CentralProjection.one, fun _ _ _ _ _ ↦ rfl, by simp⟩
  | @insert ψ T _ _ ih =>
    obtain ⟨P, hp, h₁, h₂⟩ := h ψ (mem_insert _ _)
    obtain ⟨Q, hq, h₃, h₄⟩ := ih (fun χ hχ ↦ h χ (mem_insert_of_mem _ hχ))
    refine ⟨P * Q, hp.mul hq, fun χ hχ f hf z ↦ ?_, fun χ hχ f hf z ↦ ?_⟩
    · rw [mul_apply_eq_comp, h₁ χ hχ f hf, h₃ χ hχ f hf]
    rcases mem_insert_iff.mp hχ with rfl | hχ
    · rw [mul_apply_eq_comp, h₂ _ (mem_singleton _) f hf]
    · rw [(hp.commute hq).eq, mul_apply_eq_comp, h₄ χ hχ f hf]

/-- Separate two finite sets whose character moduli differ pairwise
somewhere, without finding a common separating element. -/
theorem of_moduli [FiniteDimensional ℝ Z] (hs : S.Finite) (ht : T.Finite)
    (h : ∀ χ ∈ S, ∀ ψ ∈ T, ∃ g, ‖ψ g‖ ≠ ‖χ g‖) : SeparatesRows A S T := by
  apply SeparatesRows.symm
  refine finite_right hs fun χ hχ ↦ ?_
  apply SeparatesRows.symm
  refine finite_right ht fun ψ hψ ↦ ?_
  obtain ⟨g, hg⟩ := h χ hχ ψ hψ
  obtain ⟨P, hp, h₁, h₂⟩ := exists_modulus_cut A g (χ g)
  refine ⟨P, hp, ?_, ?_⟩
  · rintro _ rfl f hf
    exact h₁ f (hf g)
  · rintro _ rfl f hf
    exact h₂ _ hg f (hf g)

end SeparatesRows

end SmoothDynamics.RankOne.Coarse
