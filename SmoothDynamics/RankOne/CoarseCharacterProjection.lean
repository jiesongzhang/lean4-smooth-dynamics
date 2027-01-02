/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseCharacters
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A joint character seen by an equivariant projection

Pull complex covectors on a summand back to the full model. A nonzero
equivariant map makes their image a nonzero invariant subspace. Its
common eigenvector detects a model eigenvalue for every group element.
-/

@[expose] public section

open Function
open scoped TensorProduct

namespace SmoothDynamics.RankOne.Coarse

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A complex-valued eigenfunctional on a real space gives an eigenvalue
of the complexification. -/
theorem eigenvalue_of_covector [FiniteDimensional ℝ U] (B : Module.End ℝ U)
    {μ : ℂ} {f : U →ₗ[ℝ] ℂ} (hf : f ≠ 0) (he : f.comp B = μ • f) :
    Module.End.HasEigenvalue (B.baseChange ℂ) μ := by
  have hl : (f.liftBaseChange ℂ).comp (B.baseChange ℂ) = μ • f.liftBaseChange ℂ := by
    rw [← LinearMap.liftBaseChange_comp, he]
    exact map_smul (LinearMap.liftBaseChangeEquiv ℂ) μ f
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  intro hk
  have hs := LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hk)
  apply hf
  apply LinearMap.ext
  intro u
  obtain ⟨x, hx⟩ := hs ((1 : ℂ) ⊗ₜ[ℝ] u)
  have h := LinearMap.congr_fun hl x
  rw [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [LinearMap.zero_apply, ← LinearMap.liftBaseChange_one_tmul ℂ, ← hx,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul, h, sub_self]

variable {G : Type*} [CommGroup G]

private noncomputable def onCovectors (σ : G →* Module.End ℝ U) :
    G →* Module.End ℂ (U →ₗ[ℝ] ℂ) where
  toFun g :=
    { toFun := fun f ↦ f.comp (σ g)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro u
    change f (σ 1 u) = f u
    rw [map_one, one_apply_eq_self]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro u
    change f (σ (g * h) u) = f (σ h (σ g u))
    rw [mul_comm g h, map_mul, mul_apply_eq_comp]

/-- The eigencharacter can be measured by a fixed observable on one orbit.
The equivariant map need only be nonzero. -/
theorem character_of_projection [FiniteDimensional ℝ U]
    (σ : G →* Module.End ℝ U) (A : G →* (Z ≃L[ℝ] Z)) (r : U →ₗ[ℝ] Z)
    (hr : ∀ m, Semiconj r (σ m) (A m)) (hn : ∃ u, r u ≠ 0) :
    ∃ χ : G →* ℂ, (∀ m, Module.End.HasEigenvalue ((σ m).baseChange ℂ) (χ m)) ∧
      ∃ (l : Z →ₗ[ℝ] ℂ) (u : U), l (r u) ≠ 0 ∧ ∀ m, l (A m (r u)) = χ m * l (r u) := by
  let T : (U →ₗ[ℝ] ℂ) ≃ₗ[ℂ] ((ℂ ⊗[ℝ] U) →ₗ[ℂ] ℂ) := LinearMap.liftBaseChangeEquiv ℂ
  let : FiniteDimensional ℂ (U →ₗ[ℝ] ℂ) :=
    FiniteDimensional.of_injective T.toLinearMap T.injective
  let Q : (Z →ₗ[ℝ] ℂ) →ₗ[ℂ] (U →ₗ[ℝ] ℂ) :=
    { toFun := fun l ↦ l.comp r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hQ : LinearMap.range Q ≠ ⊥ := by
    obtain ⟨u, hu⟩ := hn
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ hu
    let l := Complex.ofRealLI.toLinearMap.comp f
    have hv : Q l ∈ LinearMap.range Q := ⟨l, rfl⟩
    intro he
    rw [he] at hv
    have h : (f (r u) : ℂ) = 0 := LinearMap.congr_fun ((Submodule.mem_bot ℂ).mp hv) u
    exact hf (Complex.ofReal_eq_zero.mp h)
  have hi (m) (f) (hf : f ∈ LinearMap.range Q) :
      onCovectors σ m f ∈ LinearMap.range Q := by
    obtain ⟨l, rfl⟩ := hf
    refine ⟨l.comp (A m).toLinearEquiv.toLinearMap, LinearMap.ext fun u ↦ ?_⟩
    change l (A m (r u)) = l (r (σ m u))
    rw [hr m u]
  obtain ⟨χ, f, ⟨l, rfl⟩, hf, hχ⟩ := exists_character_in_submodule (onCovectors σ) hQ hi
  have hu : ∃ u, Q l u ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨u, hu⟩ := hu
  refine ⟨χ, fun m ↦ eigenvalue_of_covector (σ m) hf (hχ m), l, u, hu, fun m ↦ ?_⟩
  rw [← hr m u]
  exact LinearMap.congr_fun (hχ m) u

end SmoothDynamics.RankOne.Coarse
