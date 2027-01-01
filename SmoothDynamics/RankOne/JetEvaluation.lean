/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetSpace
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Evaluation on scalar jets

The column of monomials can be replaced by evaluation on any linear
section of the space of scalar jets. Pullback reverses composition,
so the action on this column is covariant. The Taylor identity follows
by applying each coordinate, without choosing a basis of monomials.
-/

@[expose] public section

open Function
open scoped ContDiff

namespace SmoothDynamics.RankOne.ScalarJet

noncomputable section

universe u

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : ℕ)

/-- Use the normed structure on the coefficient space throughout the dual. -/
abbrev JetDual (Q F : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := Q →L[ℝ] F

/-- The dual of the image of the Taylor coefficient map. -/
abbrev Column := JetDual (Space E d) ℝ

/-- Evaluate a linear family of representatives. -/
def column (x : E) : Column E d :=
  let ev : (E → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj x
  let a : Space E d →ₗ[ℝ] germs E := repr E d
  let value : Space E d →ₗ[ℝ] ℝ := ev.comp ((germs E).subtype.comp a)
  value.toContinuousLinearMap

theorem column_zero : column E d 0 = 0 := by
  apply ContinuousLinearMap.ext
  exact fun q ↦ (repr E d q).property.2

theorem column_smooth : ContDiff ℝ ∞ (column E d) :=
  contDiff_clm_apply_iff.mpr fun q ↦ (repr E d q).property.1

variable {E} {f g : E → E}

/-- Dual pullback by a smooth map fixing the origin. -/
def matrix (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) : Column E d →L[ℝ] Column E d :=
  ContinuousLinearMap.precomp ℝ (LinearMap.toContinuousLinearMap (action d hf h0))

theorem matrix_apply (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (v : Column E d) (q : Space E d) : matrix d hf h0 v q = v (action d hf h0 q) := rfl

/-- A useful way to test an induced matrix on smooth functions. -/
theorem matrix_jet (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (v : Column E d) (a : germs E) :
    matrix d hf h0 v (jet E d a) = v (jet E d (pull hf h0 a)) := by
  rw [matrix_apply, action_jet]

/-- The identity holds exactly on the full jet, before any spectral cut. -/
theorem matrix_comp (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (v : Column E d) :
    matrix d (hf.comp hg) (by rw [comp_apply, hg0, h0]) v =
      matrix d hf h0 (matrix d hg hg0 v) := by
  apply ContinuousLinearMap.ext
  intro q
  obtain ⟨a, rfl⟩ := jet_surjective E d q
  have hp : pull (hf.comp hg) (by rw [comp_apply, hg0, h0]) a =
      pull hg hg0 (pull hf h0 a) := rfl
  simp only [matrix_jet, hp]

omit [FiniteDimensional ℝ E] in
/-- Pullback reverses the order in a one-sided inverse identity. -/
theorem action_leftInverse (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (h : LeftInverse g f) :
    LeftInverse (action d hf h0) (action d hg hg0) := by
  intro q
  obtain ⟨a, rfl⟩ := jet_surjective E d q
  have hi : pull hf h0 (pull hg hg0 a) = a := by
    apply Subtype.ext
    funext x
    exact congrArg a.val (h x)
  rw [action_jet, action_jet, hi]

omit [FiniteDimensional ℝ E] in
/-- Commuting changes of coordinates induce commuting pullbacks. -/
theorem action_commute (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (h : Function.Commute f g) :
    Function.Commute (action d hf h0) (action d hg hg0) := by
  intro q
  obtain ⟨a, rfl⟩ := jet_surjective E d q
  have hi : pull hg hg0 (pull hf h0 a) = pull hf h0 (pull hg hg0 a) := by
    apply Subtype.ext
    funext x
    exact congrArg a.val (h x)
  simp only [action_jet, hi]

/-- One-sided inverse identities pass to the finite-dimensional representation. -/
theorem matrix_leftInverse (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (h : LeftInverse g f) :
    LeftInverse (matrix d hg hg0) (matrix d hf h0) :=
  fun v ↦ ContinuousLinearMap.ext fun q ↦ congrArg v (action_leftInverse d hf h0 hg hg0 h q)

theorem matrix_commute (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (h : Function.Commute f g) :
    Function.Commute (matrix d hf h0) (matrix d hg hg0) :=
  fun v ↦ ContinuousLinearMap.ext fun q ↦ congrArg v (action_commute d hf h0 hg hg0 h q).symm

/-- The matrix of a smooth change of coordinates. -/
def representation (e : E ≃ₜ E) (he : ContDiff ℝ ∞ e)
    (hi : ContDiff ℝ ∞ e.symm) (h0 : e 0 = 0) : Column E d ≃L[ℝ] Column E d := by
  have h0' : e.symm 0 = 0 := (congrArg e.symm h0.symm).trans (e.symm_apply_apply _)
  exact ContinuousLinearEquiv.equivOfInverse (matrix d he h0) (matrix d hi h0')
    (matrix_leftInverse d he h0 hi h0' e.symm_apply_apply)
    (matrix_leftInverse d hi h0' he h0 e.apply_symm_apply)

/-- The error has zero derivatives of every retained order. This is
an equality of multilinear maps with values in the whole column. -/
theorem column_flat (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) {j : ℕ} (hj : j < d) :
    iteratedFDeriv ℝ j (column E d ∘ f - matrix d hf h0 ∘ column E d) 0 = 0 := by
  let c := column E d ∘ f - matrix d hf h0 ∘ column E d
  have hc : ContDiff ℝ ∞ c := ((column_smooth E d).comp hf).sub
    ((matrix d hf h0).contDiff.comp (column_smooth E d))
  apply ContinuousMultilinearMap.ext
  intro m
  apply ContinuousLinearMap.ext
  intro q
  let a := pull hf h0 (repr E d q) - repr E d (action d hf h0 q)
  have ha : jet E d a = 0 := by
    dsimp only [a]
    rw [map_sub, jet_repr, ← action_jet d hf h0, jet_repr, sub_self]
  have hz := (jet_eq_zero_iff d a).mp ha j hj
  change iteratedFDeriv ℝ j c 0 m q = 0
  rw [← iteratedFDeriv_clm_apply_const_apply (i := j) (u := q) (m := m) hc (by simp)]
  change iteratedFDeriv ℝ j a.val 0 m = 0
  exact DFunLike.congr_fun hz m

omit [FiniteDimensional ℝ E] in
/-- The linear term is independent of the chosen section. -/
theorem deriv_repr (hd : 1 < d) (a : germs E) :
    fderiv ℝ (repr E d (jet E d a)).val 0 = fderiv ℝ a.val 0 := by
  let b := repr E d (jet E d a)
  have hz : jet E d (b - a) = 0 := by
    dsimp only [b]
    rw [map_sub, jet_repr, sub_self]
  have hv := (jet_eq_zero_iff d (b - a)).mp hz 1 hd
  have hb := (b.property.1.differentiable (by simp) 0).hasFDerivAt
  have ha := (a.property.1.differentiable (by simp) 0).hasFDerivAt
  have he : ‖fderiv ℝ b.val 0 - fderiv ℝ a.val 0‖ = 0 := by
    rw [← (hb.sub ha).fderiv, ← norm_iteratedFDeriv_one]
    change ‖iteratedFDeriv ℝ 1 (b - a).val 0‖ = 0
    rw [hv, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

/-- Test the derivative against the jet of a smooth scalar observable. -/
theorem derivative_pairing (hd : 1 < d) (a : germs E) (x : E) :
    fderiv ℝ (column E d) 0 x (jet E d a) = fderiv ℝ a.val 0 x := by
  let ev : Column E d →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (jet E d a)
  have he : ev ∘ column E d = (repr E d (jet E d a)).val := rfl
  have hh := ev.fderiv_comp_left ((column_smooth E d).differentiable (by simp) 0)
  rw [he, deriv_repr d hd] at hh
  exact DFunLike.congr_fun hh.symm x

/-- A nonzero tangent vector is detected by a scalar linear function.
This works for any linear section, including one with higher order terms. -/
theorem column_leftInverse (hd : 1 < d) :
    ∃ L : Column E d →L[ℝ] E, LeftInverse L (fderiv ℝ (column E d) 0) := by
  let U := fderiv ℝ (column E d) 0
  have hker : LinearMap.ker U.toLinearMap = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h : U x = 0 := LinearMap.mem_ker.mp hx
    obtain ⟨l, _, hl⟩ := exists_dual_vector'' ℝ x
    let a : germs E := ⟨l, l.contDiff, map_zero l⟩
    have hm : U x (jet E d a) = fderiv ℝ l 0 x := derivative_pairing d hd a x
    rw [h, l.hasFDerivAt.fderiv, hl] at hm
    have hzero : ‖x‖ = 0 := hm.symm
    exact (norm_eq_zero.mp hzero : x = 0)
  obtain ⟨L, hL⟩ := U.toLinearMap.exists_leftInverse_of_injective hker
  exact ⟨L.toContinuousLinearMap, fun x ↦ DFunLike.congr_fun hL x⟩

end

end SmoothDynamics.RankOne.ScalarJet
