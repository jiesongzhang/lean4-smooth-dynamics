/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ShortContraction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From marked plaques to Riemannian contraction

A plaque family is measured by smooth tests on the ambient manifold.
The initial bound may depend on the test. Applying the result to the
observations of a long iterate only uses such bounds one test at a
time. The uniform estimate on their first derivatives is a conclusion.

At the center the derivative of the plaque map parametrizes a tangent
subspace. An upper bound for the size of a parameter lifting each
projected vector and the lower immersion bound convert the derivative
estimate to a bound in the actual tangent bundle.
-/

@[expose] public section

open Metric Bundle Function Filter Set Topology Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J V : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The plaques have uniform derivative bounds after observation by any
one smooth test into the fixed ambient space. -/
structure RegularPlaques (I : ModelWithCorners ℝ E H) (p : M → J → M)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : Prop where
  center : ∀ x, p x 0 = x
  smooth : ∀ x, ∀ u ∈ ball (0 : J) 1, ContMDiffAt 𝓘(ℝ, J) I ∞ (p x) u
  tests : ∀ φ : M → W, ContMDiff I 𝓘(ℝ, W) ∞ φ → ∀ r : ℕ, 0 < r →
    ∃ D : ℝ, ∀ x, ∀ u ∈ ball (0 : J) 1, ‖iteratedFDeriv ℝ r (φ ∘ p x) u‖ ≤ D

variable {p : M → J → M} {e : M → W} {F : Equiv.Perm M} {g : M → M}
    {T : V →L[ℝ] V}

/-- The uniform exponential derivative estimate extracted from the
equation with a single commuting contraction. -/
theorem RegularPlaques.derivative_decay [CompactSpace M] (hp : RegularPlaques I p W)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hg : ContMDiff I I ∞ g)
    (hc : Function.Commute F g) (S : ShortContraction e p F)
    (A : ModelPlaque g e p T) (hT : gelfandRadius T < 1) :
    ∃ D t : ℝ, 0 ≤ D ∧ 0 < t ∧ t < 1 ∧ ∀ n x,
      ‖fderiv ℝ (observedPlaques g e p (n, x)) 0‖ ≤ D * t ^ n := by
  have hs (i) (u) (hu : u ∈ ball (0 : J) 1) :
      ContDiffAt ℝ ∞ (observedPlaques g e p i) u := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact ((he.comp (hg.iterate i.1)) _).comp u (hp.smooth i.2 u hu)
  obtain ⟨_, _, _, hf⟩ := S.family hc he.continuous hs A hT
  obtain ⟨C, hC, ho⟩ := A.oscillation hT
  obtain ⟨B, t, hb, ht, ht', hu⟩ :=
    oscillation_of_model (v := observedPlaques g e p) T hT hC A.pos ho
  exact hf.derivative_decay (fun _ ↦ rfl)
    (fun r hr n ↦ hp.tests _ (he.comp (hg.iterate n)) r hr) hb ht ht' hu


/-- The tangent map of a plaque at its marked center. -/
noncomputable def centerTangent (I : ModelWithCorners ℝ E H)
    (a : J → M) {x : M} (h : a 0 = x) : J →L[ℝ] TangentSpace I x := by
  subst x
  exact mfderiv 𝓘(ℝ, J) I a 0

/-- The chain rule in the fiber over the marked center. -/
theorem centerTangent_test {a : J → M} {x : M} (h : a 0 = x)
    (ha : ContMDiffAt 𝓘(ℝ, J) I ∞ a 0) (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (u : J) :
    mfderiv I 𝓘(ℝ, W) e x (centerTangent I a h u) = fderiv ℝ (e ∘ a) 0 u := by
  subst x
  have hh := mfderiv_comp 0 (he.mdifferentiable (by simp) (a 0))
    (ha.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hh
  exact (DFunLike.congr_fun hh u).symm

/-- Observing a vector after a long iterate is the same as
differentiating the observed iterate in the plaque chart. -/
theorem RegularPlaques.chain (hp : RegularPlaques I p W)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hg : ContMDiff I I ∞ g)
    (n : ℕ) (x : M) (u : J) :
    mfderiv I 𝓘(ℝ, W) e (g^[n] x)
      (tangentIterates I g n x (centerTangent I (p x) (hp.center x) u)) =
        fderiv ℝ (observedPlaques g e p (n, x)) 0 u := by
  have hh := centerTangent_test (hp.center x) (hp.smooth x _ (mem_ball_self one_pos))
    (he.comp (hg.iterate n)) u
  rw [mfderiv_comp x (he.mdifferentiable (by simp) (g^[n] x))
    ((hg.iterate n).mdifferentiable (by simp) x)] at hh
  exact hh


variable [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Riemannian contraction along a family of marked plaques. The only
uniform first-order comparison concerns lifting vectors into the
source chart. There is no comparison hypothesis on long iterates. -/
theorem RegularPlaques.contracts (hp : RegularPlaques I p W)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (hg : ContMDiff I I ∞ g) (hc : Function.Commute F g)
    (S : ShortContraction e p F) (A : ModelPlaque g e p T) (hT : gelfandRadius T < 1)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hl : ∃ K : ℝ, 0 ≤ K ∧ ∀ x (v : TangentSpace I x), ∃ u : J,
      centerTangent I (p x) (hp.center x) u = P x v ∧ ‖u‖ ≤ K * ‖v‖) :
    ContractsField g (tangentIterates I g) P := by
  obtain ⟨K, hk, hlift⟩ := hl
  obtain ⟨D, hd, hb⟩ := compact_immersion_bounds he hi
  obtain ⟨C, q, hC, hq, hq', hu⟩ := hp.derivative_decay he hg hc S A hT
  refine ⟨D * C * K, q, by positivity, hq, hq', fun n x v ↦ ?_⟩
  obtain ⟨u, h, hlu⟩ := hlift x v
  rw [← h]
  refine (hb _ _).2.trans ?_
  rw [hp.chain he hg]
  have hbound := (fderiv ℝ (observedPlaques g e p (n, x)) 0).le_of_opNorm_le_of_le
    (hu n x) hlu
  exact (mul_le_mul_of_nonneg_left hbound hd.le).trans_eq (by ring)

end SmoothDynamics.RankOne
