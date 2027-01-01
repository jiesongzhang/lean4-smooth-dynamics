/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Rates
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Passing from coarse rates to an Anosov diffeomorphism

We use the Riemannian norms on the actual tangent spaces. The derivatives
below are those of iterates of a diffeomorphism and its inverse. The signs
of the model weights determine the stable and unstable projections.

The geometric construction of the coarse projections and the two bounds
along signed rays are hypotheses in this file.
-/

@[expose] public section

open Bundle
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
    [TopologicalSpace M] [ChartedSpace H M]

/-- The family of tangent maps of nonnegative iterates. -/
noncomputable def tangentIterates (g : M → M) (n : ℕ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I (g^[n] x) :=
  mfderiv I I (g^[n]) x

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Hyperbolicity of a smooth diffeomorphism, expressed via continuous
invariant complementary projections on the Riemannian tangent bundle. -/
def IsAnosov (g : M ≃ₘ⟮I, I⟯ M) : Prop :=
  IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace I x) ∧
  ∃ S U : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
    HyperbolicSplitting (E := fun x : M ↦ TangentSpace I x) F g.toEquiv
      (tangentIterates I g.toEquiv) (tangentIterates I g.toEquiv.symm) S U

/-- Continuous projections resolving the tangent bundle, invariant in
both time directions. No norm estimate is part of the splitting data. -/
structure CoarseSplitting {ι : Type*} [Fintype ι] (g : M ≃ₘ⟮I, I⟯ M)
    (p : ι → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) : Prop where
  continuous : ∀ i, ContinuousField (E := fun x : M ↦ TangentSpace I x) F (p i)
  idempotent : ∀ x i v, p i x (p i x v) = p i x v
  annihilate : ∀ x i j, i ≠ j → ∀ v, p i x (p j x v) = 0
  total : ∀ x v, ∑ i, p i x v = v
  forward : ∀ i, IntertwinesIterates g.toEquiv (tangentIterates I g.toEquiv) (p i)
  backward : ∀ i, IntertwinesIterates g.toEquiv.symm (tangentIterates I g.toEquiv.symm) (p i)

variable [IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] {g : M ≃ₘ⟮I, I⟯ M}
    {p : ι → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- Last step of the regular-element argument. There is no condition
on rational relations among the nonzero weights. -/
theorem isAnosov_of_signed_contraction (P : CoarseSplitting I g p)
    (χ : ι → ℝ) (hχ : ∀ i, χ i ≠ 0)
    (hs : ∀ i, χ i < 0 → ContractsField g.toEquiv (tangentIterates I g.toEquiv) (p i))
    (hu : ∀ i, 0 < χ i →
      ContractsField g.toEquiv.symm (tangentIterates I g.toEquiv.symm) (p i)) :
    IsAnosov I g := by
  classical
  let s : Finset ι := Finset.univ.filter fun i ↦ χ i < 0
  have hneg : ∀ i ∈ s, ContractsField g.toEquiv (tangentIterates I g.toEquiv) (p i) :=
    fun i hi ↦ hs i (Finset.mem_filter.mp hi).2
  have hpos : ∀ i ∈ sᶜ,
      ContractsField g.toEquiv.symm (tangentIterates I g.toEquiv.symm) (p i) := by
    intro i hi
    have h : ¬ χ i < 0 := fun hn ↦ Finset.mem_compl.mp hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    exact hu i ((lt_or_gt_of_ne (hχ i)).resolve_left h)
  have hsplit := hyperbolic_of_blocks (E := fun x : M ↦ TangentSpace I x) F g.toEquiv
    (tangentIterates I g.toEquiv) (tangentIterates I g.toEquiv.symm)
    p P.continuous P.idempotent P.annihilate P.total P.forward P.backward s hneg hpos
  exact ⟨inferInstance, _, _, hsplit⟩

/-- Apply the two-branch derivative estimate of Lemma 2.4 on each
summand, in the time direction prescribed by its weight. -/
theorem isAnosov_of_signed_rates (P : CoarseSplitting I g p)
    (χ : ι → ℝ) (hχ : ∀ i, χ i ≠ 0)
    (hs : ∀ i, χ i < 0 → ModelContraction g.toEquiv (tangentIterates I g.toEquiv) (p i))
    (hu : ∀ i, 0 < χ i →
      ModelContraction g.toEquiv.symm (tangentIterates I g.toEquiv.symm) (p i)) :
    IsAnosov I g :=
  isAnosov_of_signed_contraction I P χ hχ (fun i hi ↦ (hs i hi).contracts)
    (fun i hi ↦ (hu i hi).contracts)

end SmoothDynamics.RankOne
