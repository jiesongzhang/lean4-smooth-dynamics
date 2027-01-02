/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module


public import SmoothDynamics.RankOne.CoarseRealization
public import SmoothDynamics.RankOne.CoarseOrderingSummand
public import SmoothDynamics.RankOne.CoarseCharacterStable
import Mathlib.Tactic.Choose

/-!
# A spectral test from full stable atlases

For a marked nilmanifold action, suppose the realization has smooth
full stable coordinates in finitely many Anosov directions, with
tangent spaces forming a direct sum. The test for every element then
uses the spectrum of the single original model representation.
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

/-- The chamber equivalence with geometric input on the original
stable manifolds only. Neither flags nor estimates on the marking
are inputs to this theorem. -/
theorem anosov_iff_of_stable_atlases (R : Realization I M k Λ U) (l : L ≃ₜ G)
    (D : RightTranslations.ExponentialLaws l) (P : RightTranslations.ProductCongruence l)
    (O : Original I e p) (hj : Injective e) (a : ι → Fin k → ℤ)
    (ha : ∀ i, IsAnosov I (R.α (a i)))
    (hp : ∀ i, StableAtlas (R.α (a i)).toEquiv (p i)) (b : Fin k → ℤ) :
    IsAnosov I (R.α b) ↔ ModelHyperbolic (realAction R.A (ofAdd b)) := by
  have hsplit (i) := exists_stable_summand (A := R.A) (a := a i) (R.hyperbolic (ha i))
  choose V C q hqs hq hc hs hfull using hsplit
  have hpack (i) := R.summand (ha i) O.observe hj O.immersion (hp i)
    (O.observed_leaves hj i (hp i).inject) (V i) (C i) (hc i) (hs i) (hfull i)
  choose S hA hε using hpack
  refine O.anosov_iff_of_summands (Z := fun i ↦ ↥(V i)) hj (R.m (QuotientGroup.mk 1))
    R.α R.act S hε (fun i ↦ R.dense l D P _) (realAction R.A) q ?_ hqs b Λ R.m R.expY
    R.zero (R.linear b) (R.marked b)
  intro i t
  rw [hA i]
  exact hq i t

end SmoothDynamics.RankOne.Coarse.Realization
