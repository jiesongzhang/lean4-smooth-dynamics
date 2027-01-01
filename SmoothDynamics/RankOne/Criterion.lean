/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Anosov
public import SmoothDynamics.RankOne.Ray

/-!
# A plaque criterion for Anosov elements

A continuous coarse splitting is an input. For each summand we require a
contracting model in the prescribed time direction, a family of smooth
plaques, its contraction equation and comparison with the tangent maps.
The bounds on the positive derivatives at a fixed iterate may grow
arbitrarily with that iterate.
-/

@[expose] public section

open Bundle
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] {g : M ≃ₘ⟮I, I⟯ M}
    {p : ι → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- Use the chart equation on the contracting ray of each block.
This version needs no estimate on iterates along the expanding ray of
the same block. The tangent bundle need not be trivial. -/
theorem isAnosov_of_ray_charts (P : CoarseSplitting I g p)
    (χ : ι → ℝ) (hχ : ∀ i, χ i ≠ 0)
    (E V : ι → Type*) (W : Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hs : ∀ i, χ i < 0 →
      RayCharts (W := fun x : M ↦ TangentSpace I x) g.toEquiv
        (tangentIterates I g.toEquiv) (p i) (E i) W (V i))
    (hu : ∀ i, 0 < χ i →
      RayCharts (W := fun x : M ↦ TangentSpace I x) g.toEquiv.symm
        (tangentIterates I g.toEquiv.symm) (p i) (E i) W (V i)) :
    IsAnosov I g :=
  isAnosov_of_signed_contraction I P χ hχ (fun i hi ↦ (hs i hi).contracts)
    (fun i hi ↦ (hu i hi).contracts)

end SmoothDynamics.RankOne
