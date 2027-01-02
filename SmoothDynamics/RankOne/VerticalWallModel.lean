/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.RelativeRigidity
public import SmoothDynamics.RankOne.Generic
import Mathlib.Tactic.Choose

/-!
# The vertical model from the neutral Lie algebras

Choose the generic elements by the Fitting kernel argument. The vertical
model for each relative wall is the restriction to the intersection of
the neutral algebra and the displacement ideal, in an arbitrary basis.
-/

@[expose] public section

open Function Module

namespace SmoothDynamics.RankOne

variable {κ Γ L : Type*} [CommGroup Γ] [LieRing L] [LieAlgebra ℝ L]
  [FiniteDimensional ℝ L] {ρ : Γ →* Module.End ℝ L} {K : κ → Subgroup Γ}
  {H : κ → LieSubalgebra ℝ L} {m : κ → ℕ}

/-- Restrict the generic elements to the vertical tangent spaces. The
conclusion records exactness of the image inside the ambient Lie algebra. -/
theorem WallModel.of_intersections
    (hd : ∀ k, m k = finrank ℝ ((H k).toSubmodule ⊓
      (displacementIdeal ρ (K k)).toSubmodule : Submodule ℝ L))
    (b : κ → Γ) (hb : ∀ k, b k ∈ K k)
    (hu : ∀ k, UnipotentOn ρ (K k) (fittingKernel (ρ (b k))))
    (hs : ∀ k, ∀ x ∈ H k, ρ (b k) x ∈ H k) :
    ∃ (B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)) (A : WallModel ρ K B),
      A.b = b ∧ ∀ k x, x ∈ H k ∧ x ∈ displacementIdeal ρ (K k) ↔
        ∃ v, A.vertical k v = x := by
  let W := fun k ↦ (H k).toSubmodule ⊓ (displacementIdeal ρ (K k)).toSubmodule
  have hw (k) (x) (hx : x ∈ W k) : ρ (b k) x ∈ W k := by
    refine ⟨hs k x hx.1, ?_⟩
    have ht : ρ (b k) x - x ∈ (displacementIdeal ρ (K k)).toSubmodule :=
      sub_mem_displacementIdeal (hb k) x
    change ρ (b k) x ∈ (displacementIdeal ρ (K k)).toSubmodule
    simpa only [sub_add_cancel] using
      (displacementIdeal ρ (K k)).toSubmodule.add_mem ht hx.2
  let e (k) : WallSpace (m k) ≃ₗ[ℝ] W k := LinearEquiv.ofFinrankEq _ _ (by
    change finrank ℝ (Fin (m k) → ℝ) = _
    rw [finrank_pi, Fintype.card_fin]
    exact hd k)
  let B (k) := (((e k).symm.toLinearMap.comp ((ρ (b k)).restrict (hw k))).comp
    (e k).toLinearMap).toContinuousLinearMap
  let j (k) := (W k).subtype.comp (e k).toLinearMap
  have hj (k) : Injective (j k) := Subtype.val_injective.comp (e k).injective
  have he (k v) : j k (B k v) = ρ (b k) (j k v) := by
    change ((e k) ((e k).symm (((ρ (b k)).restrict (hw k)) (e k v))) : W k).val = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let A : WallModel ρ K B := ⟨b, hb, hu, j, hj, fun k v ↦ (e k v).property.2, he⟩
  refine ⟨B, A, rfl, fun k x ↦ ?_⟩
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := (e k).surjective ⟨x, hx⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  · rintro ⟨v, rfl⟩
    exact (e k v).property

/-- Choose the generic elements and construct the model from the
no-torsion spectral test on the complexified action. -/
theorem WallModel.exists_of_spectral_test {F : Type*} [Field F] [Algebra ℝ F]
    [CharZero F] [IsAlgClosed F]
    (hd : ∀ k, m k = finrank ℝ ((H k).toSubmodule ⊓
      (displacementIdeal ρ (K k)).toSubmodule : Submodule ℝ L))
    (hf : ∀ k, ∀ g ∈ K k, NoTorsionEigenvalues ((ρ g).baseChange F))
    (hs : ∀ k, ∀ g ∈ K k, ∀ x ∈ H k, ρ g x ∈ H k) :
    ∃ (B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)) (A : WallModel ρ K B),
      ∀ k x, x ∈ H k ∧ x ∈ displacementIdeal ρ (K k) ↔
        ∃ v, A.vertical k v = x := by
  choose b hb hu using fun k ↦ exists_unipotentOn_fittingKernel_of_baseChange (hf k)
  obtain ⟨B, A, _, h⟩ := WallModel.of_intersections hd b hb hu (fun k ↦ hs k _ (hb k))
  exact ⟨B, A, h⟩

end SmoothDynamics.RankOne
