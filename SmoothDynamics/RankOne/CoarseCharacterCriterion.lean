/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseCharacters
import Mathlib.Tactic.Choose

/-!
# Chamber criterion from the simultaneous characters of the model

Each slope needs just one representative from the full spectrum.
This choice is independent of the lattice element being tested.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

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
    [PreconnectedSpace M] {g : M ≃ₘ⟮I, I⟯ M} {N : ι → ℕ}
    {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- No matching between slopes and eigenvalues of the individual test
element is required. The action may have nontrivial Jordan blocks. -/
theorem Original.anosov_iff_of_characters
    (O : Original I e p) (x₀ : M) (D : ∀ i, Generator I e (p i) (Z i) (N i))
    (R : ∀ i, LatticeData (D i) k)
    (σ : Multiplicative (Fin k → ℤ) →* Module.End ℝ U)
    (hs : ∀ j : Slopes N, ((R j.1).W j.2 ∩ spectralWeights σ).Nonempty)
    (b : Fin k → ℤ) (hg : ∀ x, g x = b +ᵥ x)
    {Y : Type*} [TopologicalSpace Y] [Group Y] (Γ : Subgroup Y) [DiscreteTopology Γ]
    (m : (Y ⧸ Γ) ≃ₜ M) (expY : U ≃ₜ Y) (h₀ : expY 0 = 1) {ρ : Y → Y}
    (hn : Semiconj expY (σ (Multiplicative.ofAdd b)) ρ)
    (hm : ∀ y, m (QuotientGroup.mk (ρ y)) = g (m (QuotientGroup.mk y))) :
    IsAnosov I g ↔ ModelHyperbolic (σ (Multiplicative.ofAdd b)) := by
  choose φ hφ using hs
  exact O.anosov_iff_model x₀ D (fun i ↦ (R i).test b hg)
    (fun j ↦ φ j (latticePoint b)) (fun j ↦ eigenvalue_of_mem_spectralWeights σ (hφ j).2 b)
    (fun j ↦ (R j.1).ray b hg j.2 (hφ j).1)
    (fun j _ hx ↦ (R j.1).wall j.2 hx) Γ m expY h₀ hn hm

end SmoothDynamics.RankOne.Coarse
