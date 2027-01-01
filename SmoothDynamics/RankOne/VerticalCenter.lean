/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Fitting
public import Mathlib.Algebra.Lie.Nilpotent

/-!
# The translation directions in Theorem B

If the displacement ideal meets the common fixed space nontrivially,
their intersection has a nonzero center. This center is invariant under
the whole action. An element of the kernel whose action on a second
quotient has no nonzero fixed vector forces the center to vanish in
that quotient too. The argument works for nilpotent Lie algebras over
any field and does not use a choice of simultaneous eigenvectors.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

variable {k Γ L : Type*} [Field k] [CommGroup Γ] [LieRing L] [LieAlgebra k L]
    {ρ : Γ →* Module.End k L} (hρ : PreservesLieBracket ρ) (K : Subgroup Γ)

include hρ in
/-- The common fixed space inside the displacement ideal. -/
def fixedVerticalAlgebra : LieSubalgebra k L where
  toSubmodule := (displacementIdeal ρ K).toSubmodule ⊓ subactionFixedSpace ρ K
  lie_mem' := by
    intro x y hx hy
    refine ⟨(displacementIdeal ρ K).lie_mem hy.1, fun g hg => ?_⟩
    rw [hρ g, hx.2 g hg, hy.2 g hg]

/-- The center of the fixed vertical algebra as a subspace of the ambient algebra. -/
def verticalCenter : Submodule k L :=
  let W := fixedVerticalAlgebra hρ K
  (LieAlgebra.center k W).toSubmodule.map W.incl.toLinearMap

theorem mem_verticalCenter_iff {x : L} :
    x ∈ verticalCenter hρ K ↔
      x ∈ fixedVerticalAlgebra hρ K ∧ ∀ y ∈ fixedVerticalAlgebra hρ K, ⁅y, x⁆ = 0 := by
  let W := fixedVerticalAlgebra hρ K
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.property, fun y hy => ?_⟩
    have h := (LieModule.mem_maxTrivSubmodule k W W z).mp hz ⟨y, hy⟩
    exact congrArg Subtype.val h
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, hx⟩, (LieModule.mem_maxTrivSubmodule k W W _).mpr fun y => ?_, rfl⟩
    exact Subtype.ext (h y y.property)

/-- Nonzero fixed vectors in the displacement ideal give nonzero translation
directions, even if the fixed vertical algebra itself is nonabelian. -/
theorem verticalCenter_ne_bot [LieRing.IsNilpotent L]
    (h : ¬ Disjoint (displacementIdeal ρ K).toSubmodule (subactionFixedSpace ρ K)) :
    verticalCenter hρ K ≠ ⊥ := by
  let W := fixedVerticalAlgebra hρ K
  have hne : W.toSubmodule ≠ ⊥ := fun he => h (disjoint_iff.mpr he)
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hi : Function.Injective W.incl := Subtype.val_injective
  let _ : LieRing.IsNilpotent W := hi.lieAlgebra_isNilpotent
  let _ : Nontrivial (LieAlgebra.center k W) :=
    LieAlgebra.non_trivial_center_of_isNilpotent
  obtain ⟨z, hz⟩ := exists_ne (0 : LieAlgebra.center k W)
  refine (Submodule.ne_bot_iff _).mpr ⟨z.val.val, ⟨z.val, z.property, rfl⟩, ?_⟩
  exact fun h => hz (Subtype.ext (Subtype.ext h))

theorem verticalCenter_commute {x y : L}
    (hx : x ∈ verticalCenter hρ K) (hy : y ∈ verticalCenter hρ K) : ⁅x, y⁆ = 0 :=
  ((mem_verticalCenter_iff hρ K).mp hy).2 x ((mem_verticalCenter_iff hρ K).mp hx).1

theorem verticalCenter_fixed : verticalCenter hρ K ≤ subactionFixedSpace ρ K :=
  fun _ hx => ((mem_verticalCenter_iff hρ K).mp hx).1.2

theorem verticalCenter_invariant (g : Γ) {x : L} (hx : x ∈ verticalCenter hρ K) :
    ρ g x ∈ verticalCenter hρ K := by
  have hW (b : Γ) {y : L} (hy : y ∈ fixedVerticalAlgebra hρ K) :
      ρ b y ∈ fixedVerticalAlgebra hρ K := by
    refine ⟨?_, fun t ht => ?_⟩
    · change ρ b y ∈ displacementIdeal ρ K
      rw [← displacementIdeal_map_action hρ K b]
      exact LieIdeal.mem_map hy.1
    · rw [commuting_apply ρ t b, hy.2 t ht]
  obtain ⟨hw, hc⟩ := (mem_verticalCenter_iff hρ K).mp hx
  refine (mem_verticalCenter_iff hρ K).mpr ⟨hW g hw, fun y hy => ?_⟩
  have h := hρ g (ρ g⁻¹ y) x
  rw [hc _ (hW g⁻¹ hy), map_zero, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    one_apply_eq_self] at h
  exact h.symm

/-- On each other quotient it suffices to test a single element of `K`.
The hypothesis is the absence of a nonzero fixed vector on that quotient,
written without quotient representatives. -/
theorem verticalCenter_le_all {S : Set (Subgroup Γ)}
    (hsep : ∀ J ∈ S, J ≠ K → ∃ b ∈ K, ∀ x, ρ b x - x ∈ displacementIdeal ρ J →
      x ∈ displacementIdeal ρ J) (J : Subgroup Γ) (hJ : J ∈ S) :
    verticalCenter hρ K ≤ (displacementIdeal ρ J).toSubmodule := by
  intro x hx
  by_cases h : J = K
  · subst J
    exact ((mem_verticalCenter_iff hρ K).mp hx).1.1
  obtain ⟨b, hb, he⟩ := hsep J hJ h
  apply he
  rw [verticalCenter_fixed hρ K hx b hb, sub_self]
  exact (displacementIdeal ρ J).zero_mem

end SmoothDynamics.RankOne
