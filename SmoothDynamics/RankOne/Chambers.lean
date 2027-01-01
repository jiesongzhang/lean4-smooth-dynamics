/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PlaqueCriterion
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Chambers on the original acting lattice

For a marked element whose plaque data have been constructed, the
Anosov property, expansivity, hyperbolicity of the linear model and
nonvanishing of all coarse weights are equivalent. No differentiability
of the marking or semisimplicity of the model is assumed.

The hypotheses are for a single element, with no passage to a power.
The issue of constructing the plaque data for every marked realization
is separate from this criterion.
-/

@[expose] public section

open Bundle Function Filter Set Topology Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, CompleteSpace (J i)] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [FiniteDimensional ℝ E] [CompactSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : ∀ i, M → J i → M} {e : M → W} {g : M ≃ₘ⟮I, I⟯ M}
    {B : Module.End ℝ U}

/-- Linear hyperbolicity is tested on the full complexification. -/
def ModelHyperbolic (B : Module.End ℝ U) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (B.baseChange ℂ) μ → ‖μ‖ ≠ 1

/-- The chamber criterion, conditional on the coarse plaque geometry. -/
theorem PlaqueAtlas.chamber_criterion {ψ : U → M}
    (hc : ContinuousAt ψ 0) (hi : ∀ᶠ w in 𝓝 (0 : U), ψ w = ψ 0 → w = 0)
    (hb : Semiconj ψ B g.toEquiv)
    (A : PlaqueAtlas I e p) (h : ∀ i, PreservesPlaques g (p i))
    (χ : ι → ℝ) (hw : ∀ i, ∃ μ : ℂ,
      Module.End.HasEigenvalue (B.baseChange ℂ) μ ∧ ‖μ‖ = Real.exp (χ i))
    (T : ∀ i, V i →L[ℝ] V i)
    (hs : ∀ i, χ i < 0 → ContractingRay g e (p i) (T i))
    (hu : ∀ i, 0 < χ i → ContractingRay g.symm e (p i) (T i)) :
    List.TFAE [IsAnosov I g, ∃ ε, ExpansiveAt g.toEquiv ε, ModelHyperbolic B,
      ∀ i, χ i ≠ 0] := by
  tfae_have 1 → 2 := fun ha ↦ ha.expansive
  tfae_have 2 → 3 := by
    rintro ⟨ε, he⟩ μ hμ
    exact he.model_hyperbolic hc hi hb hμ
  tfae_have 3 → 4 := by
    intro ht i hz
    obtain ⟨μ, hμ, he⟩ := hw i
    exact ht μ hμ (by rw [he, hz, Real.exp_zero])
  tfae_have 4 → 1 := by
    intro hχ
    exact A.isAnosov h χ hχ T hs hu
  tfae_finish


/-- On a lattice quotient local separation follows from discreteness.
The marking only has to intertwine the action topologically. -/
theorem PlaqueAtlas.anosov_iff_model {G : Type*} [TopologicalSpace G] [Group G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (m : (G ⧸ Γ) ≃ₜ M)
    (expG : U ≃ₜ G) (h0 : expG 0 = 1) {ρ : G → G}
    (hn : Semiconj expG B ρ)
    (hm : ∀ y, m (QuotientGroup.mk (ρ y)) = g (m (QuotientGroup.mk y)))
    (A : PlaqueAtlas I e p) (h : ∀ i, PreservesPlaques g (p i))
    (χ : ι → ℝ) (hw : ∀ i, ∃ μ : ℂ,
      Module.End.HasEigenvalue (B.baseChange ℂ) μ ∧ ‖μ‖ = Real.exp (χ i))
    (T : ∀ i, V i →L[ℝ] V i)
    (hs : ∀ i, χ i < 0 → ContractingRay g e (p i) (T i))
    (hu : ∀ i, 0 < χ i → ContractingRay g.symm e (p i) (T i)) :
    IsAnosov I g ↔ ModelHyperbolic B := by
  have hc := (m.continuous.comp (QuotientGroup.continuous_mk.comp expG.continuous)).continuousAt
    (x := 0)
  have hi : ∀ᶠ w in 𝓝 (0 : U), (m ∘ QuotientGroup.mk ∘ expG) w =
      (m ∘ QuotientGroup.mk ∘ expG) 0 → w = 0 := by
    filter_upwards [quotient_separates_zero Γ expG h0] with w hw
    exact fun eq ↦ hw (m.injective eq)
  have hb : Semiconj (m ∘ QuotientGroup.mk ∘ expG) B g.toEquiv := by
    intro v
    simp only [comp_apply, hn v]
    exact hm _
  exact (A.chamber_criterion hc hi hb h χ hw T hs hu).out 1 3

end SmoothDynamics.RankOne
