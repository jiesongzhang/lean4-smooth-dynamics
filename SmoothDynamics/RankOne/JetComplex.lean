/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetEvaluation
public import SmoothDynamics.RankOne.JetDecay
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Complex-valued functionals on real scalar jets

The change of coordinates acts by precomposition on the space of
complex-valued real-linear functionals. This action is complex linear
because scalars act on the values. The evaluation map takes values in
the real subspace, so all Taylor identities still use real derivatives.
-/

@[expose] public section

open Function
open scoped ContDiff

namespace SmoothDynamics.RankOne.ScalarJet

noncomputable section

universe u

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ)

/-- The complex dual column of the real scalar jet space. -/
abbrev ComplexColumn := JetDual (Space E d) ℂ

/-- Include real-valued functionals among complex-valued functionals. -/
def ofRealColumn : Column E d →L[ℝ] ComplexColumn E d :=
  ContinuousLinearMap.postcomp (Space E d) Complex.ofRealCLM

variable [FiniteDimensional ℝ E]

instance complexColumnFiniteDimensional : FiniteDimensional ℂ (ComplexColumn E d) :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ (ComplexColumn E d)

/-- Evaluate the real representatives with values in the complex column. -/
def complexColumn (x : E) : ComplexColumn E d :=
  ofRealColumn E d (column E d x)

theorem complex_column_zero : complexColumn E d 0 = 0 :=
  (congrArg (ofRealColumn E d) (column_zero E d)).trans (map_zero (ofRealColumn E d))

theorem complex_column_smooth : ContDiff ℝ ∞ (complexColumn E d) :=
  (ofRealColumn E d).contDiff.comp (column_smooth E d)

variable {E} {f g : E → E}

/-- The real part recovers the original column and its derivative. -/
theorem complex_column_leftInverse (hd : 1 < d) :
    ∃ L : ComplexColumn E d →L[ℝ] E, LeftInverse L (fderiv ℝ (complexColumn E d) 0) := by
  obtain ⟨L, hL⟩ := column_leftInverse (E := E) d hd
  let p : ComplexColumn E d →L[ℝ] Column E d :=
    ContinuousLinearMap.postcomp (Space E d) Complex.reCLM
  have he : p ∘ complexColumn E d = column E d := by
    funext x
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have hp := p.fderiv_comp_left ((complex_column_smooth E d).differentiable (by simp) 0)
  rw [he] at hp
  refine ⟨L.comp p, fun x ↦ ?_⟩
  exact (congrArg L (DFunLike.congr_fun hp.symm x)).trans (hL x)

/-- The pullback is real linear on the argument of a functional.
Precomposing with it is complex linear on the functional itself. -/
def complexMatrix (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) :
    ComplexColumn E d →L[ℂ] ComplexColumn E d :=
  let P : ComplexColumn E d →L[ℝ] ComplexColumn E d :=
    ContinuousLinearMap.precomp ℂ (LinearMap.toContinuousLinearMap (action d hf h0))
  { toFun := P
    map_add' := map_add P
    map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
    cont := P.continuous }

theorem complex_matrix_apply (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (v : ComplexColumn E d) (q : Space E d) :
    complexMatrix d hf h0 v q = v (action d hf h0 q) := rfl

/-- One-sided inverse identities pass to the complex column. -/
theorem complex_matrix_leftInverse (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (h : LeftInverse g f) :
    LeftInverse (complexMatrix d hg hg0) (complexMatrix d hf h0) :=
  fun v ↦ ContinuousLinearMap.ext fun q ↦ congrArg v (action_leftInverse d hf h0 hg hg0 h q)

/-- A smooth invertible change of coordinates acts by a complex linear equivalence. -/
def complexRepresentation (f : E ≃ₜ E) (hf : ContDiff ℝ ∞ f)
    (hi : ContDiff ℝ ∞ f.symm) (h0 : f 0 = 0) :
    ComplexColumn E d ≃L[ℂ] ComplexColumn E d := by
  have h0' : f.symm 0 = 0 := (congrArg f.symm h0.symm).trans (f.symm_apply_apply 0)
  exact ContinuousLinearEquiv.equivOfInverse (complexMatrix d hf h0) (complexMatrix d hi h0')
    (complex_matrix_leftInverse d hf h0 hi h0' f.symm_apply_apply)
    (complex_matrix_leftInverse d hi h0' hf h0 f.apply_symm_apply)

/-- Commuting changes of coordinates act by commuting complex matrices. -/
theorem complex_matrix_commute (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (h : Function.Commute f g) :
    Function.Commute (complexMatrix d hf h0) (complexMatrix d hg hg0) :=
  fun v ↦ ContinuousLinearMap.ext fun q ↦ congrArg v (action_commute d hf h0 hg hg0 h q).symm

/-- Extension of the values to the complex numbers preserves every vanishing
Taylor coefficient of the covariance error. -/
theorem complex_column_flat (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) {j : ℕ} (hj : j < d) :
    iteratedFDeriv ℝ j
      (complexColumn E d ∘ f - complexMatrix d hf h0 ∘ complexColumn E d) 0 = 0 := by
  let u := column E d ∘ f - matrix d hf h0 ∘ column E d
  have hu : ContDiff ℝ ∞ u := ((column_smooth E d).comp hf).sub
    ((matrix d hf h0).contDiff.comp (column_smooth E d))
  have hz : iteratedFDeriv ℝ j u 0 = 0 := column_flat d hf h0 hj
  have he : complexColumn E d ∘ f - complexMatrix d hf h0 ∘ complexColumn E d =
      ofRealColumn E d ∘ u := by
    funext x
    exact (map_sub (ofRealColumn E d) (column E d (f x))
      (matrix d hf h0 (column E d x))).symm
  rw [he, (ofRealColumn E d).iteratedFDeriv_comp_left (i := j) hu.contDiffAt (by simp), hz]
  apply ContinuousMultilinearMap.ext
  intro m
  exact map_zero (ofRealColumn E d)

end

end SmoothDynamics.RankOne.ScalarJet
