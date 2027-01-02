/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseRate
public import SmoothDynamics.RankOne.CoarseWallSequence
public import SmoothDynamics.RankOne.CoarseChamber

/-!
# The chamber criterion from full marked charts and linear estimates

No coarse plaque, projection in smooth coordinates, or periodic jet
is part of this input. The hypotheses refer to the original smooth
charts, their joint marking, the action in them, and model estimates
on the full logarithmic spaces.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

section LinearRate

variable {X Z E W : Type*} [MetricSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {p : X → E → X} {e : X → W} {M : Marked e p Z N} {g : Equiv.Perm X}

/-- The model estimate on one signed ray, with a polynomial loss. -/
def TestAction.SignedBound (G : TestAction M g) (i : Fin N) (χ : ℝ) : Prop :=
  let A := if χ < 0 then G.T else G.T.symm
  ∃ (C t : ℝ) (d : ℕ), 0 ≤ t ∧ t < 1 ∧ ∀ n : ℕ, 0 < n →
    ‖(A ^ n).toContinuousLinearMap.comp (M.L.P i.val)‖ ≤ C * (1 + (n : ℝ)) ^ d * t ^ n

theorem TestAction.radius (G : TestAction M g) {i : Fin N} {χ : ℝ}
    (h : G.SignedBound i χ) : gelfandRadius (G.signed i.val χ) < 1 := by
  obtain ⟨_, _, _, ht, ht', hb⟩ := h
  have hp : M.L.Preserved (if χ < 0 then G.T else G.T.symm) := by
    split
    · exact G.preserves
    · exact G.preserves.inverse
  exact LinearFlag.spectral_on_slope (i := i) hp ht ht' hb

end LinearRate

variable {M E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    {p : ∀ i, M → J i → M} {e : M → W}
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M]
    [FiniteDimensional ℝ E] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [∀ i, FiniteDimensional ℝ (J i)]
    {N : ι → ℕ}
    {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {B : Module.End ℝ U}
    {g : M ≃ₘ⟮I, I⟯ M}

/-- The four chamber conditions with periodic wall and signed-ray
estimates formulated directly in model logarithm coordinates. -/
theorem FullPlaques.chamber_of_marked
    (A : FullPlaques I e p) (x₀ : M)
    (D : ∀ i, Marked e (p i) (Z i) (N i)) (ho : ∀ i, (D i).Observed)
    (G : ∀ i, TestAction (D i) g.toEquiv)
    (χ : Slopes N → ℝ) (hw : ∀ j, ∃ μ : ℂ,
      Module.End.HasEigenvalue (B.baseChange ℂ) μ ∧ ‖μ‖ = Real.exp (χ j))
    (hr : ∀ j, χ j ≠ 0 → (G j.1).SignedBound j.2 (χ j))
    (hwall : ∀ j : Slopes N, ∀ x ∈ (D j.1).d, Nonempty (WallSequence (D j.1) j.2 x))
    {ψ : U → M} (hψ : ContinuousAt ψ 0)
    (hi : ∀ᶠ w in 𝓝 (0 : U), ψ w = ψ 0 → w = 0)
    (hb : Semiconj ψ B g.toEquiv) :
    List.TFAE [IsAnosov I g, ∃ ε, ExpansiveAt g.toEquiv ε, ModelHyperbolic B,
      ∀ j, χ j ≠ 0] := by
  let T (j : Slopes N) := (G j.1).signed j.2.val (χ j)
  refine A.chamber_criterion (V := fun j : Slopes N ↦ Z j.1) (R := fun i ↦ (D i).R)
    x₀ (fun i ↦ (D i).direction x₀) (fun i ↦ (G i).commutes)
    (fun i ↦ (D i).carries (G i).action (G i).preserves (G i).diff)
    χ hw T ?_ ?_ ?_ hψ hi hb
  · intro j hj
    exact (G j.1).negative (ho j.1) j.2.isLt ((G j.1).radius (hr j hj.ne)) hj
  · intro j hj
    exact (G j.1).positive (ho j.1) j.2.isLt ((G j.1).radius (hr j hj.ne')) hj
  · intro j x
    exact (hwall j x.val x.property).elim fun S ↦ S.wall x.property

/-- On a marked lattice quotient the local separation required above
comes from the discrete subgroup. -/
theorem FullPlaques.anosov_iff_model
    (A : FullPlaques I e p) (x₀ : M)
    (D : ∀ i, Marked e (p i) (Z i) (N i)) (ho : ∀ i, (D i).Observed)
    (G : ∀ i, TestAction (D i) g.toEquiv)
    (χ : Slopes N → ℝ) (hw : ∀ j, ∃ μ : ℂ,
      Module.End.HasEigenvalue (B.baseChange ℂ) μ ∧ ‖μ‖ = Real.exp (χ j))
    (hr : ∀ j, χ j ≠ 0 → (G j.1).SignedBound j.2 (χ j))
    (hwall : ∀ j : Slopes N, ∀ x ∈ (D j.1).d, Nonempty (WallSequence (D j.1) j.2 x))
    {Y : Type*} [TopologicalSpace Y] [Group Y] (Γ : Subgroup Y) [DiscreteTopology Γ]
    (m : (Y ⧸ Γ) ≃ₜ M) (expY : U ≃ₜ Y) (h₀ : expY 0 = 1) {ρ : Y → Y}
    (hn : Semiconj expY B ρ)
    (hm : ∀ y, m (QuotientGroup.mk (ρ y)) = g (m (QuotientGroup.mk y))) :
    IsAnosov I g ↔ ModelHyperbolic B := by
  let ψ := m ∘ QuotientGroup.mk ∘ expY
  have hc : ContinuousAt ψ 0 :=
    (m.continuous.comp (QuotientGroup.continuous_mk.comp expY.continuous)).continuousAt
  have hi : ∀ᶠ w in 𝓝 (0 : U), ψ w = ψ 0 → w = 0 := by
    filter_upwards [quotient_separates_zero Γ expY h₀] with w h
    exact fun hw ↦ h (m.injective hw)
  have hb : Semiconj ψ B g.toEquiv := by
    intro z
    simp only [ψ, comp_apply, hn z]
    exact hm _
  exact (A.chamber_of_marked x₀ D ho G χ hw hr hwall hc hi hb).out 1 3


end SmoothDynamics.RankOne.Coarse
