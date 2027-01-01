/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HigherChainRule
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Scalar jets at a fixed point

A jet records the derivatives of orders strictly below `d`. We take the
image of the derivative map, so every jet has a smooth representative.
The higher chain rule shows that pullback preserves the kernel. Hence the
induced linear action is independent of the choice of representatives.
-/

@[expose] public section

open scoped ContDiff

universe u

namespace SmoothDynamics.RankOne.ScalarJet

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth representatives vanishing at the origin. Equality in this
submodule is equality of functions on the whole space. -/
noncomputable def germs : Submodule ℝ (E → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g ∧ g 0 = 0}
  zero_mem' := ⟨contDiff_zero_fun, rfl⟩
  add_mem' := by
    rintro g h ⟨hg, hg₀⟩ ⟨hh, hh₀⟩
    exact ⟨hg.add hh, by rw [Pi.add_apply, hg₀, hh₀, add_zero]⟩
  smul_mem' := by
    rintro c g ⟨hg, hg₀⟩
    exact ⟨hg.const_smul c, by rw [Pi.smul_apply, hg₀, smul_zero]⟩

/-- The derivatives at the origin, without factorial normalization. -/
noncomputable def coefficients (d : ℕ) :
    germs E →ₗ[ℝ] (∀ i : Fin d, E [×(i : ℕ)]→L[ℝ] ℝ) where
  toFun g i := iteratedFDeriv ℝ i g.val 0
  map_add' g h := by
    funext i
    exact iteratedFDeriv_add_apply (i := i) (x := (0 : E))
      (g.property.1.contDiffAt.of_le (by simp)) (h.property.1.contDiffAt.of_le (by simp))
  map_smul' c g := by
    funext i
    exact iteratedFDeriv_const_smul_apply (a := c) (i := i) (x := (0 : E))
      (g.property.1.contDiffAt.of_le (by simp))

/-- The space of realizable scalar jets of order less than `d`. -/
noncomputable abbrev Space (d : ℕ) := LinearMap.range (coefficients E d)

instance finiteDimensional [FiniteDimensional ℝ E] (d : ℕ) :
    FiniteDimensional ℝ (Space E d) := by
  have h (i : Fin d) : FiniteDimensional ℝ (E [×(i : ℕ)]→L[ℝ] ℝ) := by
    let L : (E [×(i : ℕ)]→L[ℝ] ℝ) →ₗ[ℝ] ((Π _ : Fin i, E) →ₘₗ[ℝ] ℝ) :=
      ContinuousMultilinearMap.toMultilinearMapLinear
    exact FiniteDimensional.of_injective L fun _ _ hxy ↦
      ContinuousMultilinearMap.toMultilinearMap_injective hxy
  have := @FiniteDimensional.finiteDimensional_pi' ℝ _ (Fin d) _
    (fun i : Fin d ↦ E [×(i : ℕ)]→L[ℝ] ℝ) _ _ h
  exact FiniteDimensional.finiteDimensional_submodule (Space E d)

/-- Projection to the space of jets. -/
noncomputable def jet (d : ℕ) : germs E →ₗ[ℝ] Space E d :=
  (coefficients E d).rangeRestrict

theorem jet_surjective (d : ℕ) : Function.Surjective (jet E d) :=
  (coefficients E d).surjective_rangeRestrict

theorem exists_repr (d : ℕ) :
    ∃ r : Space E d →ₗ[ℝ] germs E, (jet E d).comp r = LinearMap.id := by
  let : Module.Projective ℝ (Space E d) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace ℝ (Space E d))
  exact (jet E d).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (jet_surjective E d))

/-- Choose a linear family of smooth representatives. -/
noncomputable def repr (d : ℕ) : Space E d →ₗ[ℝ] germs E :=
  Classical.choose (exists_repr E d)

variable {E}

theorem jet_repr {d : ℕ} (q : Space E d) : jet E d (repr E d q) = q :=
  LinearMap.congr_fun (Classical.choose_spec (exists_repr E d)) q

theorem jet_eq_zero_iff (d : ℕ) (g : germs E) :
    jet E d g = 0 ↔ ∀ i : ℕ, i < d → iteratedFDeriv ℝ i g.val 0 = 0 := by
  constructor
  · intro h i hi
    have he : coefficients E d g = 0 := congrArg Subtype.val h
    exact congrFun he ⟨i, hi⟩
  · intro h
    apply Subtype.ext
    change coefficients E d g = 0
    funext i
    exact h i i.isLt

/-- Pullback of representatives by a smooth map fixing the origin. -/
noncomputable def pull {f : E → E} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) :
    germs E →ₗ[ℝ] germs E where
  toFun g := ⟨g.val ∘ f, g.property.1.comp hf, by rw [Function.comp_apply, h0, g.property.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Each summand in the chain rule contains an outer derivative of order
at most the order of the derivative being computed. -/
theorem jet_pull_eq_zero (d : ℕ) {f : E → E} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (g : germs E) (hg : jet E d g = 0) : jet E d (pull hf h0 g) = 0 := by
  rw [jet_eq_zero_iff] at hg ⊢
  intro i hi
  change iteratedFDeriv ℝ i (g.val ∘ f) 0 = 0
  have h := chain_rule_norm_sum (x := (0 : E)) (f := f) (g := g.val) i
    g.property.1.contDiffAt hf.contDiffAt
  apply norm_eq_zero.mp
  refine le_antisymm (h.trans_eq (Finset.sum_eq_zero ?_)) (norm_nonneg _)
  intro c _
  rw [h0, hg c.length (lt_of_le_of_lt c.length_le hi), norm_zero, zero_mul]

/-- Pullback on the finite-order jet space. -/
noncomputable def action (d : ℕ) {f : E → E} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) :
    Module.End ℝ (Space E d) :=
  ((jet E d).comp (pull hf h0)).comp (repr E d)

/-- The pullback action can be computed using any representative. -/
theorem action_jet (d : ℕ) {f : E → E} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (g : germs E) : action d hf h0 (jet E d g) = jet E d (pull hf h0 g) := by
  have h : jet E d (repr E d (jet E d g) - g) = 0 := by
    rw [map_sub, jet_repr, sub_self]
  have hk := jet_pull_eq_zero d hf h0 _ h
  rw [map_sub, map_sub, sub_eq_zero] at hk
  exact hk

end SmoothDynamics.RankOne.ScalarJet
