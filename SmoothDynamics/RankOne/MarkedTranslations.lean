/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Checks
public import SmoothDynamics.RankOne.TranslatedFibers

/-!
# Transporting the concrete homogeneous projection

The marking is only a homeomorphism. Transport the right translations
and identify the orbit relation of the normal subgroup with the fibers
of the explicit homogeneous projection after marking. Countability of
the stabilizers comes from discreteness of the original lattice.
-/

@[expose] public section

open Function Set TopologicalSpace

namespace SmoothDynamics.RankOne.HomogeneousSpace

variable {G M L : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M]
    (Λ : Subgroup G) (c : G ⧸ Λ ≃ₜ M)

/-- The transported right action in the inverted convention of `translations`. -/
def markedTranslations : RightTranslations G M where
  act g := (c.symm.toEquiv.trans ((translations Λ).act g)).trans c.toEquiv
  one x := by
    change c ((translations Λ).act 1 (c.symm x)) = x
    rw [(translations Λ).one, c.apply_symm_apply]
  mul a b x := by
    change c ((translations Λ).act (a * b) (c.symm x)) =
      c ((translations Λ).act b (c.symm (c ((translations Λ).act a (c.symm x)))))
    rw [(translations Λ).mul, c.symm_apply_apply]

theorem continuous_markedTranslations [IsTopologicalGroup G] (g : G) :
    Continuous ((markedTranslations Λ c).act g) :=
  c.continuous.comp ((continuous_const (y := g⁻¹)).smul c.symm.continuous)

theorem continuous_marked_orbit [IsTopologicalGroup G] (x : M) :
    Continuous (fun g ↦ (markedTranslations Λ c).act g x) :=
  c.continuous.comp (continuous_inv.smul continuous_const)

/-- In marked coordinates every stabilizer is conjugate to the lattice. -/
theorem marked_stabilizer (x : M) (g : G) (hg : c.symm x = QuotientGroup.mk g) (a : G) :
    (markedTranslations Λ c).act a x = x ↔ g⁻¹ * a * g ∈ Λ := by
  rw [← c.symm.injective.eq_iff]
  change c.symm (c ((translations Λ).act a (c.symm x))) = c.symm x ↔ _
  rw [c.symm_apply_apply, hg]
  change QuotientGroup.mk (s := Λ) (a⁻¹ * g) = QuotientGroup.mk g ↔ _
  rw [QuotientGroup.eq, mul_inv_rev, inv_inv]

theorem countable_marked_stabilizer [SecondCountableTopology G] [DiscreteTopology Λ]
    (x : M) : {g | (markedTranslations Λ c).act g x = x}.Countable := by
  have : Countable Λ := separableSpace_iff_countable.mp inferInstance
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (c.symm x)
  refine (countable_range (fun l : Λ ↦ g * (l : G) * g⁻¹)).mono ?_
  intro a ha
  have hm := (marked_stabilizer Λ c x g hg.symm a).mp ha
  exact ⟨⟨_, hm⟩, by simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]⟩

variable [TopologicalSpace L] [LieRing L] [LieAlgebra ℝ L] (e : L ≃ₜ G)
    (D : RightTranslations.ExponentialLaws e) (P : RightTranslations.ProductCongruence e)
    (J : LieIdeal ℝ L)

/-- Closedness of the normal subgroup follows in exponential coordinates. -/
theorem isClosed_subgroupOfIdeal [FiniteDimensional ℝ L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] :
    IsClosed (subgroupOfIdeal e D P J : Set G) :=
  e.isClosedMap _ J.toSubmodule.isClosed_of_finiteDimensional

/-- The exact model-fiber input of the neutral-box criterion. -/
theorem marked_projection_fibers (a b : M) :
    (projection Λ e D P J ∘ c.symm) a = (projection Λ e D P J ∘ c.symm) b ↔
      ∃ n ∈ subgroupOfIdeal e D P J, (markedTranslations Λ c).act n a = b := by
  rw [comp_apply, comp_apply, ← sameCoset_iff_projection_eq]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨e v, ⟨v, hv, rfl⟩, (congrArg c h).trans (c.apply_symm_apply b)⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
    exact ⟨v, hv, c.injective (h.trans (c.apply_symm_apply b).symm)⟩

end SmoothDynamics.RankOne.HomogeneousSpace
