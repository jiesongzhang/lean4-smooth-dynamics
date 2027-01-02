/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseJordanDetect
public import SmoothDynamics.RankOne.CoarseCharacterProjection

/-!
# Restriction to an invariant real projection

The restricted representation is simultaneously a subrepresentation
and a quotient. Its eigenrows lift to eigenrows fixed by the projection.
-/

@[expose] public section

open Function Set Multiplicative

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

/-- Restrict every lattice element to the image of the same projection. -/
noncomputable def restrictAction (h : CentralProjection A P) :
    G →* (LinearMap.range P ≃L[ℝ] LinearMap.range P) where
  toFun g := by
    let T := (A g).toLinearEquiv.toLinearMap.restrict
      (p := LinearMap.range P) (q := LinearMap.range P) (h.mem_range g)
    have hi : Injective T := by
      intro x y he
      exact Subtype.ext ((A g).injective (congrArg Subtype.val he))
    exact (LinearEquiv.ofBijective T
      ⟨hi, LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  map_one' := by
    refine ContinuousLinearEquiv.ext fun x ↦ Subtype.ext ?_
    exact congrArg (fun B : U ≃L[ℝ] U ↦ B x.val) (map_one A)
  map_mul' g t := by
    refine ContinuousLinearEquiv.ext fun x ↦ Subtype.ext ?_
    exact congrArg (fun B : U ≃L[ℝ] U ↦ B x.val) (map_mul A g t)

theorem restrictAction_apply (g : G) (x : LinearMap.range P) :
    (h.restrictAction g x).val = A g x.val := rfl

theorem restrictAction_projection (g : G) :
    Semiconj P.rangeRestrict (A g) (h.restrictAction g) :=
  fun x ↦ Subtype.ext (h.equivariant g x)

theorem restrictAction_inclusion (g : G) :
    Semiconj (LinearMap.range P).subtype (h.restrictAction g) (A g) :=
  fun _ ↦ rfl

end CentralProjection

variable {k : ℕ} {B : Multiplicative (Fin k → ℤ) →* (U ≃L[ℝ] U)}
    [FiniteDimensional ℝ U]

/-- The lifted row is fixed by the projection on the full space. -/
theorem CentralProjection.lift_row (h : CentralProjection B P) {χ}
    (hχ : χ ∈ charactersIn (rowAction h.restrictAction) ⊤) :
    ∃ f : U →L[ℝ] ℂ, f ≠ 0 ∧ Eigenrow B χ f ∧ ∀ x, f (P x) = f x := by
  obtain ⟨l, _, hl, he⟩ := hχ
  let f := l.comp P.rangeRestrict.toContinuousLinearMap
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hz
    apply hl
    refine ContinuousLinearMap.ext fun x ↦ ?_
    obtain ⟨u, rfl⟩ := P.surjective_rangeRestrict x
    exact congrArg (fun v : U →L[ℝ] ℂ ↦ v u) hz
  · intro g x
    change l (P.rangeRestrict (B g x)) = χ g * l (P.rangeRestrict x)
    rw [h.restrictAction_projection g x]
    exact eigenrow_iff.mpr he g _
  · intro x
    apply congrArg l
    exact Subtype.ext (LinearMap.congr_fun h.idem.eq x)

/-- Unit eigenvalues on the real model can be tested by complex rows. -/
theorem row_hyperbolic {a : Fin k → ℤ} (ha : ModelHyperbolic (realAction B (ofAdd a)))
    {χ} (hχ : χ ∈ charactersIn (rowAction B) ⊤) : ‖χ (ofAdd a)‖ ≠ 1 := by
  obtain ⟨f, _, hf, he⟩ := hχ
  have hn : f.toLinearMap ≠ 0 := fun h ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h))
  refine ha _ (eigenvalue_of_covector _ hn ?_)
  exact LinearMap.ext (eigenrow_iff.mpr he (ofAdd a))

end SmoothDynamics.RankOne.Coarse
