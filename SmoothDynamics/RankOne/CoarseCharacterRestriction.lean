/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseJordanCut
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Restriction to an invariant real projection

The restricted representation is simultaneously a subrepresentation
and a quotient. Both intertwining identities hold for all elements.
-/

@[expose] public section

open Function

namespace SmoothDynamics.RankOne.Coarse

variable {G U : Type*} [CommGroup G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : G →* (U ≃L[ℝ] U)} {P : Module.End ℝ U}

/-- The algebraic representation underlying the real linear action. -/
noncomputable def realAction (A : G →* (U ≃L[ℝ] U)) : G →* Module.End ℝ U where
  toFun g := (A g).toLinearEquiv.toLinearMap
  map_one' := congrArg (fun B : U ≃L[ℝ] U ↦ B.toLinearEquiv.toLinearMap) (map_one A)
  map_mul' g t := congrArg (fun B : U ≃L[ℝ] U ↦ B.toLinearEquiv.toLinearMap) (map_mul A g t)

namespace CentralProjection

variable (h : CentralProjection A P)

include h in
theorem mem_range (g : G) (x : U) (hx : x ∈ LinearMap.range P) :
    A g x ∈ LinearMap.range P := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨A g z, h.equivariant g z⟩

include h in
theorem projection_fixed (x : LinearMap.range P) : P x.val = x.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy, ← mul_apply_eq_comp, h.idem.eq]

variable [FiniteDimensional ℝ U]

noncomputable def restrictEquiv (h : CentralProjection A P) (g : G) :
    LinearMap.range P ≃L[ℝ] LinearMap.range P := by
  let T := (A g).toLinearEquiv.toLinearMap.restrict
    (p := LinearMap.range P) (q := LinearMap.range P) (h.mem_range g)
  have hi : Injective T := by
    intro x y he
    exact Subtype.ext ((A g).injective (congrArg Subtype.val he))
  exact (LinearEquiv.ofBijective T
    ⟨hi, LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv

/-- Restrict every lattice element to the image of the same projection. -/
noncomputable def restrictAction (h : CentralProjection A P) :
    G →* (LinearMap.range P ≃L[ℝ] LinearMap.range P) where
  toFun := h.restrictEquiv
  map_one' := by
    apply ContinuousLinearEquiv.ext
    funext x
    exact Subtype.ext (congrArg (fun B : U ≃L[ℝ] U ↦ B x.val) (map_one A))
  map_mul' g t := by
    apply ContinuousLinearEquiv.ext
    funext x
    exact Subtype.ext (congrArg (fun B : U ≃L[ℝ] U ↦ B x.val) (map_mul A g t))

theorem restrictAction_apply (g : G) (x : LinearMap.range P) :
    (h.restrictAction g x).val = A g x.val := rfl

theorem restrictAction_projection (g : G) :
    Semiconj P.rangeRestrict (A g) (h.restrictAction g) :=
  fun x ↦ Subtype.ext (h.equivariant g x)

theorem restrictAction_inclusion (g : G) :
    Semiconj (LinearMap.range P).subtype (h.restrictAction g) (A g) :=
  fun _ ↦ rfl

end CentralProjection

end SmoothDynamics.RankOne.Coarse
