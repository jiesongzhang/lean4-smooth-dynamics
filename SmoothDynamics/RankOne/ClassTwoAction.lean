/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NeutralSubgroupModels

/-!
# Recovering the group action in nilpotency class at most two

In global exponential coordinates, a bracket-preserving representation
determines an action by group automorphisms. The constructions in both
directions are inverse and the exponential displacement subgroups are
invariant under the resulting action.
-/

@[expose] public section

namespace SmoothDynamics.RankOne.RightTranslations.TwoStep

variable {Γ L G : Type*} [CommGroup Γ] [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [Group G] [TopologicalSpace G]
    (e : L ≃ₜ G) (T : TwoStep (⇑e)) {ρ : Γ →* Module.End ℝ L}
    (hρ : PreservesLieBracket ρ)

theorem inducedMap_one (x : G) : T.inducedMap e hρ 1 x = x := by
  obtain ⟨v, rfl⟩ := e.surjective x
  rw [T.inducedMap_exp, map_one, one_apply_eq_self]

theorem inducedMap_mul (g h : Γ) (x : G) :
    T.inducedMap e hρ (g * h) x = T.inducedMap e hρ g (T.inducedMap e hρ h x) := by
  obtain ⟨v, rfl⟩ := e.surjective x
  rw [T.inducedMap_exp, T.inducedMap_exp, T.inducedMap_exp, map_mul, mul_apply_eq_comp]

/-- The action in exponential coordinates, bundled as automorphisms. -/
def inducedAction : Γ →* MulAut G where
  toFun g := {
    toFun := T.inducedMap e hρ g
    invFun := T.inducedMap e hρ g⁻¹
    left_inv := fun x ↦ by rw [← T.inducedMap_mul, inv_mul_cancel, T.inducedMap_one]
    right_inv := fun x ↦ by rw [← T.inducedMap_mul, mul_inv_cancel, T.inducedMap_one]
    map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun x ↦ T.inducedMap_one e hρ x
  map_mul' g h := MulEquiv.ext fun x ↦ T.inducedMap_mul e hρ g h x

theorem inducedAction_exp (g : Γ) (v : L) :
    T.inducedAction e hρ g (e v) = e (ρ g v) :=
  T.inducedMap_exp e hρ g v

/-- Invariance of the subgroup corresponding to a displacement ideal. -/
theorem inducedAction_mem (K : Subgroup Γ) (g : Γ) {x : G}
    (hx : x ∈ expIdeal e T.laws T.productCongruence (displacementIdeal ρ K)) :
    T.inducedAction e hρ g x ∈
      expIdeal e T.laws T.productCongruence (displacementIdeal ρ K) := by
  obtain ⟨v, hv, rfl⟩ := hx
  rw [T.inducedAction_exp, mem_expIdeal_iff]
  let f : L →ₗ⁅ℝ⁆ L := { ρ g with map_lie' := fun {x y} ↦ hρ g x y }
  have he : LieIdeal.map f (displacementIdeal ρ K) = displacementIdeal ρ K :=
    displacementIdeal_map_action hρ K g
  exact he ▸ LieIdeal.mem_map (f := f) hv

variable [ContinuousSMul ℝ L] [T2Space L]

/-- The marked group action is recovered exactly from its linear action. -/
theorem inducedAction_linearAction (U : Γ →* MulAut G)
    (hc : ∀ g, Continuous (U g : G → G)) :
    T.inducedAction e (HomogeneousSpace.preservesLieBracket e T U hc) = U := by
  apply MonoidHom.ext
  intro g
  apply MulEquiv.ext
  intro x
  obtain ⟨v, rfl⟩ := e.surjective x
  rw [T.inducedAction_exp, HomogeneousSpace.exp_linearAction]

variable [IsTopologicalAddGroup L] [FiniteDimensional ℝ L]

theorem inducedAction_continuous (g : Γ) :
    Continuous (T.inducedAction e hρ g : G → G) :=
  e.continuous.comp ((ρ g).continuous_of_finiteDimensional.comp e.symm.continuous)

/-- Conversely the automorphisms constructed from the given linear
representation give that same representation in logarithmic coordinates. -/
theorem linearAction_inducedAction :
    HomogeneousSpace.linearAction e T (T.inducedAction e hρ)
      (T.inducedAction_continuous e hρ) = ρ := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  apply e.injective
  rw [HomogeneousSpace.exp_linearAction, T.inducedAction_exp]

end SmoothDynamics.RankOne.RightTranslations.TwoStep
