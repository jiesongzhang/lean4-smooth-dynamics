/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseOriginal
public import SmoothDynamics.RankOne.CoarseElements
public import SmoothDynamics.RankOne.CoarseModelChamber

/-!
# Chamber criterion from the original leaf coordinates

The data on each summand consist of the original global immersed
leaf charts, their bi-Hölder marking and a contracting element.
The wall elements and the tested element act smoothly on the manifold.
All slope charts, uniform bounds, and derivatives of lifted actions
used in the argument are constructed below.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

universe u

/-- Polynomial times exponential decay on one projected model ray. -/
def Generator.Element.RayBound {M E H Z : Type*} {J W : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : M → W} {p : M → J → M} {N : ℕ} {D : Generator I e p Z N} {g : M ≃ₘ⟮I, I⟯ M}
    (G : D.Element g) (i : Fin N) (χ : ℝ) : Prop :=
  let A := if χ < 0 then G.T else G.T.symm
  ∃ (C t : ℝ) (d : ℕ), 0 ≤ t ∧ t < 1 ∧ ∀ n : ℕ, 0 < n →
    ‖(A ^ n).toContinuousLinearMap.comp (D.flag.P i.val)‖ ≤ C * (1 + (n : ℝ)) ^ d * t ^ n

variable {M E H : Type*} {W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [IsManifold I ∞ M] {e : M → W} [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] {ι : Type*} [Fintype ι] {J : ι → Type u}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, FiniteDimensional ℝ (J i)] {p : ∀ i, M → J i → M}
    [PreconnectedSpace M] {g : M ≃ₘ⟮I, I⟯ M} {N : ι → ℕ}
    {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {B : Module.End ℝ U}

/-- The equivalence of the four chamber conditions, beginning with the
original full immersed plaques. No regularity of the slope projections
or of the lifted wall elements is assumed. -/
theorem Original.chamber_criterion
    (O : Original I e p) (x₀ : M) (D : ∀ i, Generator I e (p i) (Z i) (N i))
    (G : ∀ i, (D i).Element g)
    (χ : Slopes N → ℝ) (hw : ∀ j, ∃ μ : ℂ,
      Module.End.HasEigenvalue (B.baseChange ℂ) μ ∧ ‖μ‖ = Real.exp (χ j))
    (hr : ∀ j, χ j ≠ 0 → (G j.1).RayBound j.2 (χ j))
    (hwall : ∀ j : Slopes N, ∀ x ∈ (D j.1).d, Nonempty ((D j.1).WallElements j.2 x))
    {ψ : U → M} (hψ : ContinuousAt ψ 0)
    (hi : ∀ᶠ w in 𝓝 (0 : U), ψ w = ψ 0 → w = 0)
    (hb : Semiconj ψ B g.toEquiv) :
    List.TFAE [IsAnosov I g, ∃ ε, ExpansiveAt g.toEquiv ε, ModelHyperbolic B,
      ∀ j, χ j ≠ 0] := by
  let := FiniteDimensional.completeSpace ℝ W
  let L := fun i ↦ (D i).data (O.immersed i)
  let A := fun i ↦ (G i).test (O.immersed i)
  refine O.full.chamber_of_marked (Z := Z) (N := N) x₀ L (fun i ↦ O.observed i (L i))
    A χ hw hr ?_ hψ hi hb
  intro j x hx
  exact (hwall j x hx).map (fun S ↦ S.sequence (O.immersed j.1))

/-- For a marked lattice quotient, hyperbolicity of the linear model is
equivalent to the Anosov property of the tested diffeomorphism. -/
theorem Original.anosov_iff_model
    (O : Original I e p) (x₀ : M) (D : ∀ i, Generator I e (p i) (Z i) (N i))
    (G : ∀ i, (D i).Element g)
    (χ : Slopes N → ℝ) (hw : ∀ j, ∃ μ : ℂ,
      Module.End.HasEigenvalue (B.baseChange ℂ) μ ∧ ‖μ‖ = Real.exp (χ j))
    (hr : ∀ j, χ j ≠ 0 → (G j.1).RayBound j.2 (χ j))
    (hwall : ∀ j : Slopes N, ∀ x ∈ (D j.1).d, Nonempty ((D j.1).WallElements j.2 x))
    {Y : Type*} [TopologicalSpace Y] [Group Y] (Γ : Subgroup Y) [DiscreteTopology Γ]
    (m : (Y ⧸ Γ) ≃ₜ M) (expY : U ≃ₜ Y) (h₀ : expY 0 = 1) {ρ : Y → Y}
    (hn : Semiconj expY B ρ)
    (hm : ∀ y, m (QuotientGroup.mk (ρ y)) = g (m (QuotientGroup.mk y))) :
    IsAnosov I g ↔ ModelHyperbolic B := by
  let := FiniteDimensional.completeSpace ℝ W
  let L := fun i ↦ (D i).data (O.immersed i)
  let A := fun i ↦ (G i).test (O.immersed i)
  refine O.full.anosov_iff_model (Z := Z) (N := N) x₀ L (fun i ↦ O.observed i (L i))
    A χ hw hr ?_ Γ m expY h₀ hn hm
  intro j x hx
  exact (hwall j x hx).map (fun S ↦ S.sequence (O.immersed j.1))


end SmoothDynamics.RankOne.Coarse
