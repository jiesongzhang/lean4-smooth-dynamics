/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Checks
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Logarithmic coordinates for the neutral-box construction

The ideal and the group are expressed in any fixed normed linear
coordinates. The existing product congruence gives the one-parameter
law. In nilpotency class at most two the explicit bracket formula gives
smoothness of multiplication in these coordinates.
-/

@[expose] public section

open Function Set
open scoped ContDiff

namespace SmoothDynamics.RankOne.HomogeneousSpace

variable {L G : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L]
    [Group G] [TopologicalSpace G] (e : L ≃ₜ G)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : V ≃L[ℝ] L)

/-- The exponential in a choice of normed coordinates. -/
def exponentialChart : V ≃ₜ G := u.toHomeomorph.trans e

/-- The kernel ideal in the same coordinates. -/
def linearKernel (J : LieIdeal ℝ L) : Submodule ℝ V :=
  J.toSubmodule.comap u.toLinearEquiv.toLinearMap

theorem exponential_mem_ideal (D : RightTranslations.ExponentialLaws e)
    (P : RightTranslations.ProductCongruence e) (J : LieIdeal ℝ L) (v : V) :
    exponentialChart e u v ∈ subgroupOfIdeal e D P J ↔ v ∈ linearKernel u J := by
  constructor
  · rintro ⟨w, hw, he⟩
    change u v ∈ J
    exact (show w = u v from e.injective he) ▸ hw
  · exact fun h ↦ ⟨u v, h, rfl⟩

theorem exponential_line (P : RightTranslations.ProductCongruence e) (v : V) (t s : ℝ) :
    exponentialChart e u ((t + s) • v) =
      exponentialChart e u (t • v) * exponentialChart e u (s • v) := by
  have hz : ⁅t • u v, s • u v⁆ ∈ (⊥ : LieIdeal ℝ L) := by
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    exact (⊥ : LieIdeal ℝ L).zero_mem
  obtain ⟨w, hw, h⟩ := P ⊥ _ _ hz
  change w = 0 at hw
  change e (u ((t + s) • v)) = e (u (t • v)) * e (u (s • v))
  rw [map_smul u, map_smul u, map_smul u, h, hw, add_zero, add_smul]

/-- Smoothness required for the local product box and the neutral action. -/
def SmoothLogProduct (z : V ≃ₜ G) : Prop :=
  ContDiff ℝ ∞ (fun p : V × V ↦ z.symm (z p.1 * z p.2))

/-- For two-step products smoothness in logarithmic coordinates follows
from bilinearity, without any separately supplied Lie group structure. -/
theorem smoothLogProduct_twoStep [FiniteDimensional ℝ V] (T : RightTranslations.TwoStep e) :
    SmoothLogProduct (exponentialChart e u) := by
  let b (x : V) : V →ₗ[ℝ] V :=
    { toFun := fun y ↦ u.symm ⁅u x, u y⁆
      map_add' := fun y z ↦ by simp only [map_add, lie_add]
      map_smul' := fun a y ↦ by simp only [RingHom.id_apply, map_smul, lie_smul] }
  let B : V →ₗ[ℝ] (V →L[ℝ] V) :=
    { toFun := fun x ↦ (b x).toContinuousLinearMap
      map_add' := fun x y ↦ by
        apply ContinuousLinearMap.ext
        intro z
        change u.symm ⁅u (x + y), u z⁆ = u.symm ⁅u x, u z⁆ + u.symm ⁅u y, u z⁆
        rw [map_add, add_lie, map_add]
      map_smul' := fun a x ↦ by
        apply ContinuousLinearMap.ext
        intro z
        change u.symm ⁅u (a • x), u z⁆ = a • u.symm ⁅u x, u z⁆
        rw [map_smul, smul_lie, map_smul] }
  have hb : ContDiff ℝ ∞ (fun p : V × V ↦ b p.1 p.2) :=
    (B.toContinuousLinearMap.contDiff.comp contDiff_fst).clm_apply contDiff_snd
  have he : (fun p : V × V ↦ (exponentialChart e u).symm
      (exponentialChart e u p.1 * exponentialChart e u p.2)) =
      fun p ↦ p.1 + p.2 + (2 : ℝ)⁻¹ • b p.1 p.2 := by
    funext p
    change u.symm (e.symm (e (u p.1) * e (u p.2))) =
      p.1 + p.2 + (2 : ℝ)⁻¹ • u.symm ⁅u p.1, u p.2⁆
    rw [T.product, e.symm_apply_apply, map_add, map_add, map_smul, u.symm_apply_apply,
      u.symm_apply_apply]
  rw [SmoothLogProduct, he]
  exact (contDiff_fst.add contDiff_snd).add (contDiff_const.smul hb)

end SmoothDynamics.RankOne.HomogeneousSpace
