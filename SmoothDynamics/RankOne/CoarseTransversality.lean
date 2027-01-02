/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module


public import SmoothDynamics.RankOne.CoarseReturnStep
import Mathlib.Tactic.Positivity

/-!
# Tangency to the stable subspace

The forward chord estimate bounds observed derivatives on the tangent
to a stable plaque along an unbounded sequence of times. The pullback
estimate forces its unstable projection to vanish.
-/

@[expose] public section

open Bundle Filter Function Metric Set Topology Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {g : M ≃ₘ⟮I, I⟯ M}

theorem IsAnosov.inverse (h : IsAnosov I g) : IsAnosov I g.symm := by
  obtain ⟨S, U, hs⟩ := h.2
  exact ⟨h.1, U, S, hs.unstable_continuous, hs.stable_continuous,
    hs.unstable_projection, hs.stable_projection,
    fun x v ↦ (add_comm _ _).trans (hs.complementary x v),
    hs.unstable_backward, hs.unstable_forward, hs.stable_backward, hs.stable_forward,
    hs.unstable_contraction, hs.stable_contraction⟩

namespace Coarse

variable [I.Boundaryless] [FiniteDimensional ℝ E] [CompactSpace M]
    {J W : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : M → J → M} {e : M → W}

/-- Every tangent vector to the given full stable atlas has zero
projection onto any invariant backward contracting summand. -/
theorem StableAtlas.zero_projection (P : StableAtlas g.toEquiv p) (ha : IsAnosov I g)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (hp : ∀ x, ContMDiff 𝓘(ℝ, J) I ∞ (p x))
    {U : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hu : IntertwinesIterates g.toEquiv.symm (tangentIterates I g.toEquiv.symm) U)
    (hc : ContractsField g.toEquiv.symm (tangentIterates I g.toEquiv.symm) U)
    (x : M) (z : J) : U x (centerTangent I (p x) (P.zero x) z) = 0 := by
  let := ha.1
  let := FiniteDimensional.proper ℝ J
  have hf : ContMDiff I I ∞ g.toEquiv := g.contMDiff
  have hg : ContMDiff I I ∞ g.toEquiv.symm := g.symm.contMDiff
  obtain ⟨D, _, hb⟩ := compact_immersion_bounds he hi
  obtain ⟨m, δ, hm, hδ, hd⟩ := contracting_chords ha he hi
  have hq : ContDiff ℝ ∞ (e ∘ p x) := contMDiff_iff_contDiff.mp (he.comp (hp x))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : J) 1).exists_bound_of_continuousOn
    (hq.continuous_fderiv (by simp)).continuousOn
  let v := centerTangent I (p x) (P.zero x) z
  by_contra hn
  have hv : 0 < ‖U x v‖ := norm_pos_iff.mpr hn
  let K := (|C| * ‖z‖ + 1) / ‖U x v‖
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_observed_pullback hg hf hu hc he
    (fun y w ↦ (hb y w).2) hK)
  let n := m * N
  have h₁ : K * ‖U x v‖ ≤ ‖mfderiv I 𝓘(ℝ, W) (e ∘ g.toEquiv^[n]) x v‖ :=
    hN n (Nat.le_mul_of_pos_left N hm) x v
  unfold v at h₁
  rw [centerTangent_test (P.zero x) (hp x 0) (he.comp (hf.iterate n))] at h₁
  have h₂ : ‖fderiv ℝ ((e ∘ g.toEquiv^[n]) ∘ p x) 0‖ ≤ |C| := by
    apply norm_fderiv_le_of_lip' ℝ (abs_nonneg C)
    filter_upwards [P.forward_close hf.continuous x hδ, closedBall_mem_nhds (0 : J) one_pos]
      with u hu' hu''
    simp only [comp_apply, P.zero, ← dist_eq_norm]
    refine (hd _ _ hu' N).trans ((mul_le_of_le_one_left dist_nonneg
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_)
    have h : ‖(e ∘ p x) u - (e ∘ p x) 0‖ ≤ |C| * ‖u - 0‖ :=
      (convex_closedBall (0 : J) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ hq.differentiable (by simp) y)
        (fun y hy ↦ (hC y hy).trans (le_abs_self _)) (mem_closedBall_self zero_le_one) hu''
    simpa only [comp_apply, P.zero, ← dist_eq_norm] using h
  have h₃ := h₁.trans (((fderiv ℝ ((e ∘ g.toEquiv^[n]) ∘ p x) 0).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))
  change K * ‖U x v‖ ≤ _ at h₃
  unfold K at h₃
  rw [div_mul_cancel₀ _ hv.ne'] at h₃
  exact (lt_add_one _).not_ge h₃

end Coarse

end SmoothDynamics.RankOne
