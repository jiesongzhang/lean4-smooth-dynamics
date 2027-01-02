/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PullbackRate
public import SmoothDynamics.RankOne.Chord
public import SmoothDynamics.RankOne.Escape
public import SmoothDynamics.RankOne.Converse
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Tactic.Positivity

/-!
# Anosov diffeomorphisms are expansive

Use a smooth embedding into a Euclidean space to measure chords. The
two observed iterates dominate complementary components of each tangent
vector. Local strict differentiability and compactness then give a
common separation scale for all orbits, for any compatible metric.

This proves the dynamical input in the reverse implication of Theorem
A(i). The last theorem only requires a local separation property of
the map intertwining the linear model with the given diffeomorphism.
-/

@[expose] public section

open Bundle Function Filter Set Topology Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {g : M ≃ₘ⟮I, I⟯ M}

/-- A common time step works in both directions. This estimate
also gives Hölder bounds for arbitrary continuous semiconjugacies. -/
theorem IsAnosov.chord_doubling (h : IsAnosov I g) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W}
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)) :
    ∃ (n : ℕ) (δ : ℝ), 0 < n ∧ 0 < δ ∧ ∀ x y, dist x y < δ → 2 * dist (e x) (e y) ≤
      max (dist (e (g.toEquiv^[n] x)) (e (g.toEquiv^[n] y)))
        (dist (e (g.toEquiv.symm^[n] x)) (e (g.toEquiv.symm^[n] y))) := by
  let := h.1
  obtain ⟨S, U, hs⟩ := h.2
  obtain ⟨D, hD, hb⟩ := compact_immersion_bounds he hj
  have hf : ContMDiff I I ∞ g.toEquiv := g.contMDiff
  have hg : ContMDiff I I ∞ g.toEquiv.symm := g.symm.contMDiff
  have hK : 0 ≤ 8 * D := by positivity
  have hu := eventually_observed_pullback hf hg hs.stable_forward hs.stable_contraction he
    (fun y v ↦ (hb y v).2) hK
  have hv := eventually_observed_pullback hg hf hs.unstable_backward hs.unstable_contraction he
    (fun y v ↦ (hb y v).2) hK
  obtain ⟨n, hn₀, hm, hn⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hu.and hv)).exists
  have hf' := he.comp (hf.iterate n)
  have hg' := he.comp (hg.iterate n)
  have hd (x : M) (v : TangentSpace I x) :
      8 * ‖mfderiv I 𝓘(ℝ, W) e x v‖ ≤
        ‖mfderiv I 𝓘(ℝ, W) (e ∘ g.toEquiv^[n]) x v‖ +
        ‖mfderiv I 𝓘(ℝ, W) (e ∘ g.toEquiv.symm^[n]) x v‖ := by
    have ht := norm_add_le (S x v) (U x v)
    rw [hs.complementary, add_comm] at ht
    refine (mul_le_mul_of_nonneg_left (hb x v).1 (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left ht hK).trans ?_
    rw [mul_add]
    exact add_le_add (hn x v) (hm x v)
  obtain ⟨δ, hδ, hl⟩ := chord_scale fun x ↦ local_chord_doubling he hf' hg' x (hj x) (hd x)
  exact ⟨n, δ, hn₀, hδ, hl⟩

/-- Every smooth Anosov diffeomorphism of a compact manifold without
boundary is expansive for any compatible metric. -/
theorem IsAnosov.expansive (h : IsAnosov I g) :
    ∃ ε, ExpansiveAt g.toEquiv ε := by
  obtain ⟨d, e, he, hi, hj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨n, δ, _, hδ, hl⟩ := h.chord_doubling he hj
  exact expansive_of_chord_doubling (CompactSpace.uniformContinuous_of_continuous he.continuous)
    hi.injective n n hδ hl

/-- The Anosov condition rules out unit-modulus complex eigenvalues
of every linear model intertwined by a map separating zero locally. -/
theorem IsAnosov.model_hyperbolic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : Module.End ℝ V} {ψ : V → M} (h : IsAnosov I g) (hc : ContinuousAt ψ 0)
    (hi : ∀ᶠ w in 𝓝 (0 : V), ψ w = ψ 0 → w = 0)
    (hb : Semiconj ψ B g.toEquiv) {μ : ℂ} (hμ : Module.End.HasEigenvalue (B.baseChange ℂ) μ) :
    ‖μ‖ ≠ 1 := by
  obtain ⟨ε, he⟩ := h.expansive
  exact he.model_hyperbolic hc hi hb hμ

end SmoothDynamics.RankOne
