/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseOrderingData
public import SmoothDynamics.RankOne.CoarseCharacterModel
import Mathlib.Tactic.Choose

/-!
# Anosov elements from unordered real summands

The full summands are linear factors of the original representation.
Every nonzero slope projection is then detected by the model.
-/

@[expose] public section

open Function Set Multiplicative
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

universe u

open Bundle Manifold
open scoped Bundle

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {k : ℕ} {M E H : Type*} {W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [IsManifold I ∞ M] {e : M → W} [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] [AddAction (Fin k → ℤ) M] {ι : Type*} [Fintype ι] {J : ι → Type u}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, FiniteDimensional ℝ (J i)] {p : ∀ i, M → J i → M}
    [PreconnectedSpace M] {g : M ≃ₘ⟮I, I⟯ M} {N : ι → ℕ}
    {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [∀ i, FiniteDimensional ℝ (Z i)]

/-- The signs, order, growth and correspondence with the spectrum are
derived from the real invariant splitting into coarse summands. -/
theorem Original.anosov_iff_of_unordered
    (O : Original I e p) (x₀ : M) (D : ∀ i, Generator I e (p i) (Z i) (N i))
    (R : ∀ i, UnorderedData (D i) k)
    (σ : Multiplicative (Fin k → ℤ) →* Module.End ℝ U)
    (q : ∀ i, U →ₗ[ℝ] Z i) (hq : ∀ i m, Semiconj (q i) (σ m) ((R i).A m))
    (hs : ∀ i, Surjective (q i))
    (b : Fin k → ℤ) (hg : ∀ x, g x = b +ᵥ x)
    {Y : Type*} [TopologicalSpace Y] [Group Y] (Γ : Subgroup Y) [DiscreteTopology Γ]
    (m : (Y ⧸ Γ) ≃ₜ M) (expY : U ≃ₜ Y) (h₀ : expY 0 = 1) {ρ : Y → Y}
    (hn : Semiconj expY (σ (ofAdd b)) ρ)
    (hm : ∀ y, m (QuotientGroup.mk (ρ y)) = g (m (QuotientGroup.mk y))) :
    IsAnosov I g ↔ ModelHyperbolic (σ (ofAdd b)) := by
  choose τ S hA _ _ using fun i ↦ (R i).reorder
  refine O.anosov_iff_of_projections x₀ (fun i ↦ (D i).reorder (τ i)) S σ q
    ?_ ?_ b hg Γ m expY h₀ hn hm
  · intro i t
    rw [hA i]
    exact hq i t
  · intro j
    change ∃ u, ((D j.1).flag.reorder (τ j.1)).P j.2.val (q j.1 u) ≠ 0
    rw [LinearFlag.reorder_P]
    by_contra! he
    apply (R j.1).nonzero (τ j.1 j.2)
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨u, rfl⟩ := hs j.1 z
    exact he u

end SmoothDynamics.RankOne.Coarse
