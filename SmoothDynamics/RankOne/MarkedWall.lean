/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.MarkedComparison
public import SmoothDynamics.RankOne.WallCoordinates
public import SmoothDynamics.RankOne.JointDerivatives

/-!
# A wall relation from the common marked neutral model

A generator, a change of origin and a marked vertical action supply all
return and translation data needed for a relative wall. The two ambient
parametrizations must agree with their markings, and the two quotient
charts must be related by the prescribed base comparison. Nondegeneracy
of the vertical equation is left to the algebraic criterion.
-/

@[expose] public section

open Filter Function Topology Set
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne

variable {ι C D Y : Type*} {V W : Type}
  [TopologicalSpace ι] [Group C] [TopologicalSpace C] [Group D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]

/-- Continuous dependence of the marked return follows from the two
directions of the topological marking. -/
theorem NeutralMarking.return_continuous (P : NeutralMarking ι C W) (M : NeutralModel C D V)
    (i : ι) : ∀ᶠ p in 𝓝 (i, 0), ContinuousAt (uncurry (P.returns M)) p := by
  have h : Tendsto M.map (𝓝 1) (𝓝 1) := by simpa using M.map_cont.tendsto 1
  have ht := continuousAt_fst.tendsto.prodMk_nhds (h.comp (P.read_tendsto i))
  filter_upwards [ht.eventually (P.mark_cont i), P.read_cont i] with p hm hr
  exact hm.comp (x := p) (f := fun z : ι × W ↦ (z.1, M.map (P.read z.1 z.2)))
    (continuousAt_fst.prodMk (M.map_cont.continuousAt.comp hr))

variable [NormedSpace ℝ W] [ContinuousMul C] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Build a wall before imposing the fixed-space assumption. Continuity
of the return derivatives follows by interpolation from uniform bounds. -/
def MarkedPlaqueRegularity.wallCoordinates [CompactSpace ι]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : NeutralMarking ι C W} {M : NeutralModel C D V}
    {y : ι → D → Y} {σ : ι → ι} (A : MarkedPlaqueRegularity P M y σ)
    {B : V →L[ℝ] V} (hB : M.linear = B) : WallCoordinates ι W Y B where
  Q := P.projection M y
  T := P.returns M
  S := P.moves M
  dimensions := A.dimension
  quotient := A.quotient
  centered := A.projection_zero
  submersion := A.onto
  returns := (P.return_smooth M σ A.generator A.transport).continuous_derivatives
    (P.return_continuous M)
  translates := A.move
  zero := P.move_zero M
  return_base := P.return_base M y
  move_base := P.move_base M y
  free := P.free_derivative M A.move.smooth
  covariance := hB ▸ P.covariance M

variable {κ : Type*} {n m : κ → ℕ} {X X' : κ → Type*}
    [∀ k, TopologicalSpace (X k)] [∀ k, TopologicalSpace (X' k)]
    [∀ k, ChartedSpace (WallSpace (n k)) (X k)]
    [∀ k, ChartedSpace (WallSpace (n k)) (X' k)]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ∀ k, X k → X' k} {B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)}
    {U : Set E} [CompactSpace U] {f : E → F} {p : E → W → E} {q : U → W → F}

omit [NormedSpace ℝ W] [ContinuousMul C] [FiniteDimensional ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The ambient marked comparison on the common model parameter
gives the chart identity on a uniform neighborhood of the origins. -/
theorem NeutralMarking.ambient {P P' : NeutralMarking U C W}
    (h : ∀ x : U, ∀ᶠ z : U × C in 𝓝 (x, 1),
      q z.1 (P'.mark z.1 z.2) = f (p z.1 (P.mark z.1 z.2))) :
    UniformNear (fun x : U ↦ fun u ↦ q x (P.comparison P' x u) = f (p x u)) := by
  refine UniformNear.of_compact fun x ↦ ?_
  have ht := continuousAt_fst.tendsto.prodMk_nhds (P.read_tendsto x)
  filter_upwards [ht.eventually (h x), P.mark_read x] with z hz he
  exact hz.trans (congrArg (f ∘ p z.1) he)

/-- Construct an actual relative wall from the two marked models. The
ambient and base chart identities concern the original group parameter. -/
theorem WallRelation.of_markings (k : κ)
    {P P' : NeutralMarking U C W} {M : NeutralModel C D (WallSpace (m k))}
    {y y' : U → D → WallSpace (n k)} {σ σ' : U → U}
    (A : MarkedPlaqueRegularity P M y σ) (A' : MarkedPlaqueRegularity P' M y' σ')
    (hB : M.linear = B k) (hq : UniformlySmooth q)
    (hf : ∀ x : U, ∀ᶠ z : U × C in 𝓝 (x, 1),
      q z.1 (P'.mark z.1 z.2) = f (p z.1 (P.mark z.1 z.2)))
    (a : X k) (b : X' k) (c : U → WallSpace (n k)) (hc : Continuous c)
    (hmem : ∀ x, c x ∈ comparisonDomain 𝓘(ℝ, WallSpace (n k))
      𝓘(ℝ, WallSpace (n k)) (g k) a b)
    (hb : ∀ x : U, ∀ᶠ z : U × C in 𝓝 (x, 1),
      let G := inComparisonCharts 𝓘(ℝ, WallSpace (n k))
        𝓘(ℝ, WallSpace (n k)) (g k) a b
      y' z.1 (M.quotient z.2) =
        G (c z.1 + y z.1 (M.quotient z.2)) - G (c z.1)) :
    WallRelation (n := n) g B f p U :=
  ⟨q, P.comparison P', hq, NeutralMarking.ambient hf,
    Or.inr ⟨k, A.wallCoordinates hB, A'.wallCoordinates hB, a, b, c, hc, hmem,
      P.intertwining P' M y y' hb⟩⟩

end SmoothDynamics.RankOne
