/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseAtlas
public import SmoothDynamics.RankOne.CoarseDirection
public import SmoothDynamics.RankOne.Chambers

/-!
# The chamber criterion from contraction data on the full plaques

For each full summand first delete endpoints in the given order. Choose
bounded parameters on every child and restrict to a common disk at each
slope. This constructs the actual atlas, invariance, and signed rays
required by the chamber criterion. The periodic return data only have
to be checked at a dense set of centers.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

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
    {N : ι → ℕ} {R : ∀ i, ℕ → M → J i → J i}
    {V : Slopes N → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {B : Module.End ℝ U}
    {g : M ≃ₘ⟮I, I⟯ M}

/-- Chamber criterion using the periodic wall extensions, one at each
stage. No smoothness or transverse frame of the slope plaques appears
in the hypotheses. -/
theorem FullPlaques.chamber_criterion
    (A : FullPlaques I e p) (x₀ : M) (D : ∀ i, Direction e (p i) (R i) (N i))
    (hc : ∀ i, Function.Commute (D i).F g)
    (hg : ∀ i, Carries (R i) (N i) (p i) g)
    (χ : Slopes N → ℝ) (hw : ∀ j, ∃ μ : ℂ,
      Module.End.HasEigenvalue (B.baseChange ℂ) μ ∧ ‖μ‖ = Real.exp (χ j))
    (T : ∀ j, V j →L[ℝ] V j)
    (hs : ∀ j, χ j < 0 → ModelRate g e (p j.1) (R j.1) j.2.val (T j))
    (hu : ∀ j, 0 < χ j → ModelRate g.symm e (p j.1) (R j.1) j.2.val (T j))
    (hwall : ∀ j : Slopes N, ∀ x : (D j.1).d, Wall (R j.1) j.2.val x.val)
    {ψ : U → M} (hψ : ContinuousAt ψ 0)
    (hi : ∀ᶠ w in 𝓝 (0 : U), ψ w = ψ 0 → w = 0)
    (hb : Semiconj ψ B g.toEquiv) :
    List.TFAE [IsAnosov I g, ∃ ε, ExpansiveAt g.toEquiv ε, ModelHyperbolic B,
      ∀ j, χ j ≠ 0] := by
  choose L hL using fun i ↦ (D i).split (fun k ↦ hwall ⟨i, k⟩)
  let Y := fun j : Slopes N ↦ ↥(Fiber (lin (L j.1 j.2.val)) x₀)
  have hS (j : Slopes N) : Nonempty (Slice (R j.1) j.2.val (L j.1 j.2.val) (Y j)) :=
    ((hL j.1).block j.2.val j.2.isLt).slice_at x₀
  let S := fun j ↦ Classical.choice (hS j)
  choose a ha hr h₁ h₂ using fun j : Slopes N ↦
    (D j.1).choose_scale (S j) j.2.isLt (g := g.toEquiv) (hc j.1) (hs j) (hu j)
      ((S j).regular_plaques (A.regular j.1))
  have atlas : PlaqueAtlas I e (refined p S a) := A.atlas hL S a ha hr
  have hpres (j : Slopes N) : PreservesPlaques g (refined p S a j) :=
    (S j).preserves j.2.isLt (hg j.1) (ha j)
  let : ∀ j, CompleteSpace (Y j) := fun j ↦ FiniteDimensional.completeSpace ℝ (Y j)
  exact atlas.chamber_criterion hψ hi hb hpres χ hw T h₁ h₂

/-- The same result with the wall extensions proved from the periodic
spectral return and model orbit estimates. -/
theorem FullPlaques.chamber_of_spectral
    (A : FullPlaques I e p) (x₀ : M) (D : ∀ i, Direction e (p i) (R i) (N i))
    (hc : ∀ i, Function.Commute (D i).F g)
    (hg : ∀ i, Carries (R i) (N i) (p i) g)
    (χ : Slopes N → ℝ) (hw : ∀ j, ∃ μ : ℂ,
      Module.End.HasEigenvalue (B.baseChange ℂ) μ ∧ ‖μ‖ = Real.exp (χ j))
    (T : ∀ j, V j →L[ℝ] V j)
    (hs : ∀ j, χ j < 0 → ModelRate g e (p j.1) (R j.1) j.2.val (T j))
    (hu : ∀ j, 0 < χ j → ModelRate g.symm e (p j.1) (R j.1) j.2.val (T j))
    {Z : ∀ j : Slopes N, (D j.1).d → Type*} [∀ j x, NormedAddCommGroup (Z j x)]
    (hwall : ∀ j : Slopes N, ∀ x : (D j.1).d, Nonempty
      (SpectralWall (R j.1) j.2.val x.val (Z j x)))
    {ψ : U → M} (hψ : ContinuousAt ψ 0)
    (hi : ∀ᶠ w in 𝓝 (0 : U), ψ w = ψ 0 → w = 0)
    (hb : Semiconj ψ B g.toEquiv) :
    List.TFAE [IsAnosov I g, ∃ ε, ExpansiveAt g.toEquiv ε, ModelHyperbolic B,
      ∀ j, χ j ≠ 0] :=
  A.chamber_criterion x₀ D hc hg χ hw T hs hu
    (fun j x ↦ (hwall j x).elim SpectralWall.extension) hψ hi hb


end SmoothDynamics.RankOne.Coarse
