/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseJordanDetect
import Mathlib.Tactic.Choose

/-!
# Real projections for the classes of a character partition

Any labeling of the row characters that only depends on their moduli
defines a direct sum of real invariant subspaces. The labels need not
separate all weights and no Jordan basis has to be chosen.
-/

@[expose] public section

open Function Multiplicative Set

namespace SmoothDynamics.RankOne.Coarse

variable {k N : ℕ} {Z α : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)}
    {w : (Multiplicative (Fin k → ℤ) →* ℂ) → α} {v : Fin N → α}
    {P : Fin N → Module.End ℝ Z}

/-- Label the common eigencharacters by the real blocks they detect. -/
structure RowPartition (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z))
    (w : (Multiplicative (Fin k → ℤ) →* ℂ) → α) (v : Fin N → α)
    (P : Fin N → Module.End ℝ Z) : Prop where
  inj : Injective v
  occurs : ∀ i, ∃ χ ∈ charactersIn (rowAction A) ⊤, w χ = v i
  cover : ∀ χ ∈ charactersIn (rowAction A) ⊤, ∃ i, w χ = v i
  central : ∀ i, CentralProjection A (P i)
  keep : ∀ i χ f, f ≠ 0 → Eigenrow A χ f → w χ = v i → ∀ z, f (P i z) = f z
  kill : ∀ i χ f, f ≠ 0 → Eigenrow A χ f → w χ ≠ v i → ∀ z, f (P i z) = 0

namespace RowPartition

theorem nonzero (h : RowPartition A w v P) (i : Fin N) : P i ≠ 0 := by
  obtain ⟨χ, ⟨f, _, hf, hχ⟩, he⟩ := h.occurs i
  intro hz
  apply hf
  refine ContinuousLinearMap.ext fun z ↦ ?_
  rw [← h.keep i χ f hf (eigenrow_iff.mpr hχ) he z, hz, LinearMap.zero_apply,
    map_zero, zero_apply]

variable [FiniteDimensional ℝ Z]

theorem orthogonal (h : RowPartition A w v P) : Pairwise (fun i j ↦ P i * P j = 0) := by
  intro i j hij
  refine ((h.central i).mul (h.central j)).eq_zero fun χ f hf he z ↦ ?_
  rw [mul_apply_eq_comp]
  by_cases hi : w χ = v i
  · have hj : w χ ≠ v j := fun e ↦ hij (h.inj (hi.symm.trans e))
    rw [h.keep i χ f hf he hi, h.kill j χ f hf he hj]
  · exact h.kill i χ f hf he hi _

theorem total (h : RowPartition A w v P) : ∑ i, P i = 1 := by
  symm
  apply sub_eq_zero.mp
  refine (CentralProjection.sum h.central h.orthogonal).compl.eq_zero fun χ f hf he z ↦ ?_
  obtain ⟨i, hi⟩ := h.cover χ (he.character hf)
  rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [h.keep i χ f hf he hi, sub_self]
  · intro j _ hji
    exact h.kill j χ f hf he (fun hj ↦ hji (h.inj (hj.symm.trans hi))) z

/-- Construct a family of real projections indexed by the labels that
actually occur. -/
theorem exists_of_moduli (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z))
    (w : (Multiplicative (Fin k → ℤ) →* ℂ) → α)
    (hw : ∀ χ ψ : Multiplicative (Fin k → ℤ) →* ℂ, (∀ g, ‖ψ g‖ = ‖χ g‖) → w ψ = w χ) :
    ∃ (N : ℕ) (v : Fin N → α) (P : Fin N → Module.End ℝ Z), RowPartition A w v P := by
  classical
  let : FiniteDimensional ℂ (Z →L[ℝ] ℂ) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let S := charactersIn (rowAction A) ⊤
  have hs : S.Finite := charactersIn_finite _ _
  let := (hs.image w).fintype
  let e := (Fintype.equivFin (w '' S)).symm
  let N := Fintype.card (w '' S)
  let v (i : Fin N) := (e i).val
  have hcuts (i : Fin N) :
      SeparatesRows A {χ ∈ S | w χ = v i} {χ ∈ S | w χ ≠ v i} := by
    apply SeparatesRows.of_moduli
    · apply hs.subset
      exact fun _ h ↦ h.1
    · apply hs.subset
      exact fun _ h ↦ h.1
    intro χ hχ ψ hψ
    by_contra! h
    exact hψ.2 ((hw χ ψ h).trans hχ.2)
  unfold SeparatesRows at hcuts
  choose P hp h₁ h₂ using hcuts
  refine ⟨N, v, P, fun _ _ he ↦ e.injective (Subtype.ext he), fun i ↦ (e i).property,
    ?_, hp, ?_, ?_⟩
  · intro χ hχ
    obtain ⟨i, hi⟩ := e.surjective ⟨w χ, mem_image_of_mem _ hχ⟩
    exact ⟨i, (congrArg Subtype.val hi).symm⟩
  · exact fun i χ f hf he hi ↦ h₁ i χ ⟨he.character hf, hi⟩ f he
  · exact fun i χ f hf he hi ↦ h₂ i χ ⟨he.character hf, hi⟩ f he

end RowPartition

end SmoothDynamics.RankOne.Coarse
