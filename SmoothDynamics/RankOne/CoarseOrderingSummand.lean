/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseOrderingCriterion
public import SmoothDynamics.RankOne.CoarseExtension
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Choose

/-!
# Passing from the original full summands to the chamber test

On each stable or unstable summand the model is a linear action with
one contracting element. A smooth extension of the inverse on the
embedded manifold provides the outer map in the absorption argument.
-/

@[expose] public section

open Function Set Multiplicative Manifold
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

universe u

section One

variable {M : Type*} {J : Type u} [MetricSpace M] [NormedAddCommGroup J]
    [NormedSpace ℝ J]

/-- The original full leaf coordinates with the lattice action. -/
structure Summand (p : M → J → M) (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (k : ℕ) [AddAction (Fin k → ℤ) M] where
  marking : Marking M Z J
  A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)
  a : Fin k → ℤ
  stable : gelfandRadius (A (ofAdd a)).toContinuousLinearMap < 1
  acts : ∀ m, Acts marking p (fun x ↦ m +ᵥ x) (A (ofAdd m))
  contracts : ∀ x, ‖fderiv ℝ (marking.change (fun y ↦ a +ᵥ y) (A (ofAdd a)) x) 0‖ < 1

variable {k : ℕ} {Z E H : Type*} {W : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [AddAction (Fin k → ℤ) M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : M → W} {p : M → J → M}

/-- Any invariant decomposition into the coarse classes can be used.
The periodic set and ambient inverse are constructed in the proof. -/
theorem Summand.pack (S : Summand p Z k)
    (α : (Fin k → ℤ) → M ≃ₘ⟮I, I⟯ M) (hα : ∀ m x, α m x = m +ᵥ x)
    (ha : ∃ ε, ExpansiveAt (α S.a).toEquiv ε) (hd : Dense (periodicPts (α S.a)))
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hj : Injective e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    {N : ℕ} (L : LinearFlag Z N) (hn : ∀ i : Fin N, L.P i.val ≠ 0)
    (hp : ∀ m, L.Preserved (S.A (ofAdd m)))
    (hc : ∀ i, ∀ φ ∈ projectionWeights L S.A i, ∀ ψ ∈ projectionWeights L S.A i,
      ∃ t : ℝ, 0 < t ∧ ψ = t • φ)
    (hs : ∀ i j, i ≠ j → ∀ φ ∈ projectionWeights L S.A i, ∀ ψ ∈ projectionWeights L S.A j,
      ∀ t : ℝ, 0 < t → ψ ≠ t • φ) :
    ∃ (D : Generator I e p Z N) (R : UnorderedData D k), R.A = S.A := by
  obtain ⟨B, hB, hb⟩ := extend_observation he hj hi (he.comp (α S.a).symm.contMDiff)
  have hF : (α S.a : M → M) = (fun x ↦ S.a +ᵥ x) := funext (hα S.a)
  let D : Generator I e p Z N :=
    { marking := S.marking
      flag := L
      F := α S.a
      A := S.A (ofAdd S.a)
      stable := S.stable
      preserves := hp S.a
      action := by rw [hF]; exact S.acts S.a
      contracts := by rw [hF]; exact S.contracts
      B := B
      extension := fun x ↦ (hb (α S.a x)).trans (congrArg e ((α S.a).toEquiv.symm_apply_apply x))
      outer := fun _ ↦ hB.contDiffAt
      d := periodicPts (α S.a)
      dense := hd
      maps := (Commute.refl (α S.a : M → M)).mapsTo_periodicPts
      cycles := fun _ hx ↦ hx }
  let R : UnorderedData D k :=
    { α := α
      act := hα
      A := S.A
      a := S.a
      source := hα S.a
      model := rfl
      expansive := ha
      acts := S.acts
      preserves := hp
      nonzero := hn
      proportional := hc
      separated := hs }
  exact ⟨D, R, rfl⟩

end One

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
    [PreconnectedSpace M]
    {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [∀ i, FiniteDimensional ℝ (Z i)]


/-- Assemble all full summands once, then test any lattice element.
The representation on each summand need only be a quotient of the
original real model. -/
theorem Original.anosov_iff_of_summands
    (O : Original I e p) (hj : Injective e) (x₀ : M)
    (α : (Fin k → ℤ) → M ≃ₘ⟮I, I⟯ M) (hα : ∀ m x, α m x = m +ᵥ x)
    (S : ∀ i, Summand (p i) (Z i) k)
    (ha : ∀ i, ∃ ε, ExpansiveAt (α (S i).a).toEquiv ε)
    (hd : ∀ i, Dense (periodicPts (α (S i).a)))
    (σ : Multiplicative (Fin k → ℤ) →* Module.End ℝ U)
    (q : ∀ i, U →ₗ[ℝ] Z i) (hq : ∀ i m, Semiconj (q i) (σ m) ((S i).A m))
    (hs : ∀ i, Surjective (q i))
    (b : Fin k → ℤ)
    {Y : Type*} [TopologicalSpace Y] [Group Y] (Γ : Subgroup Y) [DiscreteTopology Γ]
    (m : (Y ⧸ Γ) ≃ₜ M) (expY : U ≃ₜ Y) (h₀ : expY 0 = 1) {ρ : Y → Y}
    (hn : Semiconj expY (σ (ofAdd b)) ρ)
    (hm : ∀ y, m (QuotientGroup.mk (ρ y)) = α b (m (QuotientGroup.mk y)))
    (hflags : ∀ i, ∃ (n : ℕ) (L : LinearFlag (Z i) n),
      (∀ j : Fin n, L.P j.val ≠ 0) ∧ (∀ t, L.Preserved ((S i).A (ofAdd t))) ∧
      (∀ j, ∀ φ ∈ projectionWeights L (S i).A j, ∀ ψ ∈ projectionWeights L (S i).A j,
        ∃ t : ℝ, 0 < t ∧ ψ = t • φ) ∧
      ∀ j l, j ≠ l → ∀ φ ∈ projectionWeights L (S i).A j,
        ∀ ψ ∈ projectionWeights L (S i).A l, ∀ t : ℝ, 0 < t → ψ ≠ t • φ) :
    IsAnosov I (α b) ↔ ModelHyperbolic (σ (ofAdd b)) := by
  have hpack (i) : ∃ (n : ℕ) (D : Generator I e (p i) (Z i) n) (R : UnorderedData D k),
      R.A = (S i).A := by
    obtain ⟨n, L, hne, hp, hc, hsep⟩ := hflags i
    exact ⟨n, (S i).pack α hα (ha i) (hd i) O.observe hj O.immersion L hne hp hc hsep⟩
  choose n D R hA using hpack
  refine O.anosov_iff_of_unordered x₀ D R σ q ?_ hs b (hα b) Γ m expY h₀ hn hm
  intro i t
  rw [hA i]
  exact hq i t

end SmoothDynamics.RankOne.Coarse
