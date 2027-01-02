/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseCharacterBound
public import SmoothDynamics.RankOne.CoarseCharacterProjection
import Mathlib.Tactic.Choose

/-!
# Chamber criterion from equivariant projections of the linear model

Projection onto the full stable or unstable summand followed by each
slope projection detects a common eigencharacter. Its weight is a
positive multiple of any representative in the given slope.
-/

@[expose] public section

open Function Set Multiplicative
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

universe u

section Summand

variable {M E H Z U : Type*} {J Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : M → Y} {p : M → J → M} {N k : ℕ} {D : Generator I e p Z N}
    [AddAction (Fin k → ℤ) M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]

/-- Realize the orientation of the slope by a model eigencharacter,
simultaneously for all elements of the lattice. -/
theorem LatticeData.slope_character (R : LatticeData D k)
    (σ : Multiplicative (Fin k → ℤ) →* Module.End ℝ U) (q : U →ₗ[ℝ] Z)
    (hq : ∀ m, Semiconj q (σ m) (R.A m))
    (i : Fin N) (hn : ∃ u, D.flag.P i.val (q u) ≠ 0) :
    ∃ χ : Multiplicative (Fin k → ℤ) →* ℂ,
      (∀ m, Module.End.HasEigenvalue ((σ m).baseChange ℂ) (χ m)) ∧
      ∀ φ ∈ R.W i, ∃ t : ℝ, 0 < t ∧ characterWeight χ = t • φ := by
  let r := (D.flag.P i.val).toLinearMap.comp q
  have hr (m) : Semiconj r (σ m) (R.A m) := by
    intro u
    change D.flag.P i.val (q (σ m u)) = R.A m (D.flag.P i.val (q u))
    rw [hq m u]
    exact (R.preserves m.toAdd i.val i.isLt (q u)).symm
  obtain ⟨χ, hσ, l, u, hl, hχ⟩ := character_of_projection σ R.A r hr hn
  refine ⟨χ, hσ, fun φ hφ ↦ ?_⟩
  exact R.bound.character_proportional (l := l.toContinuousLinearMap) (z := q u)
    (i := i) (χ := χ) hl hχ (R.negative i) hφ (R.proportional i φ hφ)

end Summand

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

/-- The linear maps to the full summands are equivariant and have a nonzero
component on every slope. All spectral identifications follow from the
operator estimates on these summands. -/
theorem Original.anosov_iff_of_projections
    (O : Original I e p) (x₀ : M) (D : ∀ i, Generator I e (p i) (Z i) (N i))
    (R : ∀ i, LatticeData (D i) k)
    (σ : Multiplicative (Fin k → ℤ) →* Module.End ℝ U)
    (q : ∀ i, U →ₗ[ℝ] Z i) (hq : ∀ i m, Semiconj (q i) (σ m) ((R i).A m))
    (hvis : ∀ j : Slopes N, ∃ u, (D j.1).flag.P j.2.val (q j.1 u) ≠ 0)
    (b : Fin k → ℤ) (hg : ∀ x, g x = b +ᵥ x)
    {Y : Type*} [TopologicalSpace Y] [Group Y] (Γ : Subgroup Y) [DiscreteTopology Γ]
    (m : (Y ⧸ Γ) ≃ₜ M) (expY : U ≃ₜ Y) (h₀ : expY 0 = 1) {ρ : Y → Y}
    (hn : Semiconj expY (σ (ofAdd b)) ρ)
    (hm : ∀ y, m (QuotientGroup.mk (ρ y)) = g (m (QuotientGroup.mk y))) :
    IsAnosov I g ↔ ModelHyperbolic (σ (ofAdd b)) := by
  choose χ hσ hr using fun j : Slopes N ↦
    (R j.1).slope_character σ (q j.1) (hq j.1) j.2 (hvis j)
  refine O.anosov_iff_model x₀ D (fun i ↦ (R i).test b hg)
    (fun j ↦ characterWeight (χ j) (latticePoint b))
    (fun j ↦ ⟨χ j (ofAdd b), hσ j _, (exp_characterWeight (χ j) b).symm⟩)
    ?_ (fun j _ hx ↦ (R j.1).wall j.2 hx) Γ m expY h₀ hn hm
  intro j
  obtain ⟨_, _, _, hW⟩ := (R j.1).bound.estimate
  obtain ⟨φ, hφ, _⟩ := hW 0 j.2
  obtain ⟨t, ht, he⟩ := hr j φ hφ
  rw [he, smul_apply, smul_eq_mul]
  intro hne
  have hφb : φ (latticePoint b) ≠ 0 := by
    intro hz
    exact hne (by rw [hz, mul_zero])
  have hs : t * φ (latticePoint b) < 0 ↔ φ (latticePoint b) < 0 := by
    constructor
    · intro hneg
      by_contra! h
      exact (not_le_of_gt hneg) (mul_nonneg ht.le h)
    · exact mul_neg_of_pos_of_neg ht
  simpa only [Generator.Element.RayBound, hs] using (R j.1).ray b hg j.2 hφ hφb

end SmoothDynamics.RankOne.Coarse
