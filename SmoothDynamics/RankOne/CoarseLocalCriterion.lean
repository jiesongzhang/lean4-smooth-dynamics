/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module


public import SmoothDynamics.RankOne.CoarseRealizationCriterion
public import SmoothDynamics.RankOne.CoarsePeriodicSmooth

/-!
# A chamber criterion from local stable disks

Local disks with controlled extensions of the coordinate changes
suffice to build the full stable atlases.
-/

@[expose] public section

open Bundle Manifold Function Multiplicative
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse.Realization

open HomogeneousSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

universe u

variable {k : ℕ} {M E H : Type*} {W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [IsManifold I ∞ M] {e : M → W} [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] [AddAction (Fin k → ℤ) M] {ι : Type*} [Fintype ι] {J : ι → Type u}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, FiniteDimensional ℝ (J i)] {p : ∀ i, M → J i → M}
    [PreconnectedSpace M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Λ : Subgroup G} [DiscreteTopology Λ]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L] [T2Space L]
    [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [FiniteDimensional ℝ L]
    [LieModule.IsNilpotent L L]


/-- The spectral equivalence from local data in the starting
directions. Only the changes of coordinates need global extensions. -/
theorem anosov_iff_of_local_disks (R : Realization I M k Λ U) (l : L ≃ₜ G)
    (D : RightTranslations.ExponentialLaws l) (P : RightTranslations.ProductCongruence l)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hj : Injective e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)) (a : ι → Fin k → ℤ)
    (ha : ∀ i, IsAnosov I (R.α (a i))) {c : ∀ i, M → J i → J i} {r : ι → ℝ}
    (S : ∀ i, SmoothLocalStable I e (R.α (a i)).toHomeomorph (p i) (c i) (r i))
    (hd : ∀ x, Bijective (assembleFrame J (fun i ↦ centerTangent I (p i x) ((S i).zero x))))
    (b : Fin k → ℤ) :
    IsAnosov I (R.α b) ↔ ModelHyperbolic (realAction R.A (ofAdd b)) := by
  let := FiniteDimensional.completeSpace ℝ W
  obtain ⟨q, O, hq, _⟩ := original_of_local S he hi hd
  exact R.anosov_iff_of_stable_atlases l D P O hj a ha hq b

end SmoothDynamics.RankOne.Coarse.Realization
