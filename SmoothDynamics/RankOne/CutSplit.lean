/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CutRadius
public import SmoothDynamics.RankOne.CutSpaces
public import SmoothDynamics.RankOne.Separation
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.LinearAlgebra.Projection

/-!
# Spectral projections of the complexified column

We use complex-valued columns of real jets. Restricting scalars preserves
the norm, so the two complex invariant subspaces give precisely the real
estimates used by the smooth embedding argument.
-/

@[expose] public section

open Function

namespace SmoothDynamics.RankOne

/-- At a fixed point, differentiability of a homeomorphism and its inverse
gives a continuous linear equivalence on tangent vectors. -/
theorem exists_tangent_equiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : W ≃ₜ W) (h0 : f 0 = 0) (hf : DifferentiableAt ℝ f 0)
    (hi : DifferentiableAt ℝ f.symm 0) :
    ∃ G : W ≃L[ℝ] W, HasFDerivAt f G.toContinuousLinearMap 0 := by
  have hi0 : f.symm 0 = 0 := f.injective ((f.apply_symm_apply 0).trans h0.symm)
  have hfi : DifferentiableAt ℝ f (f.symm 0) := by rwa [hi0]
  have hif : DifferentiableAt ℝ f.symm (f 0) := by rwa [h0]
  have hAB := fderiv_comp (0 : W) hfi hi
  have hBA := fderiv_comp (0 : W) hif hf
  rw [f.self_comp_symm, fderiv_id, hi0] at hAB
  rw [f.symm_comp_self, fderiv_id, h0] at hBA
  exact ⟨ContinuousLinearEquiv.equivOfInverse' (fderiv ℝ f 0) (fderiv ℝ f.symm 0)
    hAB.symm hBA.symm, hf.hasFDerivAt⟩

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- For a finite-dimensional invariant subspace, injectivity of the
restriction suffices for invertibility. -/
def invariantEquiv (T : W ≃L[ℂ] W) (U : Submodule ℂ W) (hu : ∀ x ∈ U, T x ∈ U) :
    U ≃L[ℂ] U := by
  let L : U →ₗ[ℂ] U := T.toLinearEquiv.toLinearMap.restrict (p := U) (q := U) hu
  have h : Injective L := by
    intro x y he
    have hxy : T x = T y := congrArg (fun z : U ↦ (z : W)) he
    exact Subtype.ext (T.injective hxy)
  exact (LinearEquiv.ofBijective L ⟨h, LinearMap.surjective_of_injective h⟩).toContinuousLinearEquiv

/-- Projection along an invariant complement intertwines the dynamics. -/
theorem projection_intertwines (T : W ≃L[ℂ] W) {U V : Submodule ℂ W} (s : IsCompl U V)
    (hu : ∀ x ∈ U, T x ∈ U) (hv : ∀ x ∈ V, T x ∈ V) :
    Semiconj (U.projectionOnto V s) T (invariantEquiv T U hu) := by
  intro x
  have h := congrArg T (Submodule.projection_add_projection_eq_self s x)
  rw [map_add] at h
  have hx : T (U.projection V s x) ∈ U := hu _ (Submodule.projection_apply_mem s x)
  have hy : T (V.projection U s.symm x) ∈ V := hv _ (Submodule.projection_apply_mem s.symm x)
  calc
    U.projectionOnto V s (T x) =
        U.projectionOnto V s (T (U.projection V s x) + T (V.projection U s.symm x)) :=
      congrArg (U.projectionOnto V s) h.symm
    _ = ⟨T (U.projection V s x), hx⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_of_mem_left s hx,
        Submodule.projectionOnto_apply_of_mem_right s hy, add_zero]
    _ = invariantEquiv T U hu (U.projectionOnto V s x) := rfl

variable [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

/-- The cut may pass through the spectrum. Eigenvalues on the boundary
are included on the discarded side. Both spaces may have dimension zero. -/
theorem exists_spectral_split (T : W ≃L[ℂ] W) {r : ℝ} (hr : 0 < r) :
    ∃ (U V : Submodule ℂ W) (A : U ≃L[ℝ] U) (F : V ≃L[ℝ] V),
      Nonempty (SpectralSplit (T.restrictScalars ℝ) A F r) := by
  obtain ⟨U, V, s, hu, hv, hs, hf⟩ := exists_cut_spaces T.toLinearEquiv.toLinearMap r
  let A := invariantEquiv T U hu
  let F := invariantEquiv T V hv
  have hslow : gelfandRadius (A.symm.toContinuousLinearMap.restrictScalars ℝ) * r < 1 := by
    apply slow_inverse_radius A
    intro z x hx he
    have he' : T x = z • (x : W) := congrArg (fun y : U ↦ (y : W)) he
    exact hs z x x.2 (fun h ↦ hx (Subtype.ext h)) he'
  have hfast : gelfandRadius (F.toContinuousLinearMap.restrictScalars ℝ) ≤ r := by
    apply fast_radius F.toContinuousLinearMap hr.le
    intro z x hx he
    have he' : T x = z • (x : W) := congrArg (fun y : V ↦ (y : W)) he
    exact hf z x x.2 (fun h ↦ hx (Subtype.ext h)) he'
  refine ⟨U, V, A.restrictScalars ℝ, F.restrictScalars ℝ, ⟨?_⟩⟩
  exact
    { i := U.subtypeL.restrictScalars ℝ
      p := (U.projectionOnto V s).toContinuousLinearMap.restrictScalars ℝ
      j := V.subtypeL.restrictScalars ℝ
      q := (V.projectionOnto U s.symm).toContinuousLinearMap.restrictScalars ℝ
      split := Submodule.projection_add_projection_eq_self s
      left := Submodule.projectionOnto_apply_left s
      right := Submodule.projectionOnto_apply_left s.symm
      inclusion := fun _ ↦ rfl
      projection := projection_intertwines T s hu hv
      fast_inclusion := fun _ ↦ rfl
      fast_projection := projection_intertwines T s.symm hv hu
      slow := hslow
      fast := hfast }

end

end SmoothDynamics.RankOne
