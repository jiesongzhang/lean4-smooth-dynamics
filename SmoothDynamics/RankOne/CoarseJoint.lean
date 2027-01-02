/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseAtlas
public import SmoothDynamics.RankOne.CompactPlaqueFamily
public import SmoothDynamics.RankOne.ImmersionBounds
import Mathlib.Tactic.Positivity

/-!
# Continuous center columns from jointly continuous full charts

Derivative convergence for a family of observed full plaques is already
available from uniform bounds on smooth tests. A local lower bound for
the immersion recovers the unobserved derivative in bundle coordinates.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

section Recovery

variable {X E J W : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Cancel a varying immersion with a common lower bound, without
choosing any projection in the ambient space. -/
theorem continuous_column {a : X} {A : X → E →L[ℝ] W} {L : X → J →L[ℝ] E}
    {B : X → J →L[ℝ] W} (ha : ContinuousAt A a) (hb : ContinuousAt B a)
    (he : ∀ᶠ x in 𝓝 a, (A x).comp (L x) = B x)
    {K : ℝ} (hk : 0 < K) (hl : ∀ᶠ x in 𝓝 a, ∀ z, ‖z‖ ≤ K * ‖A x z‖) :
    ContinuousAt L a := by
  have hc : ContinuousAt (fun x ↦ K * ‖B x - (A x).comp (L a)‖) a :=
    continuousAt_const.mul (hb.sub (ha.clm_comp continuousAt_const)).norm
  have ht : Tendsto (fun x ↦ K * ‖B x - (A x).comp (L a)‖) (𝓝 a) (𝓝 0) := by
    simpa only [he.self_of_nhds, sub_self, norm_zero, mul_zero] using hc.tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [hl, he] with x hx he'
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [← he', ← ContinuousLinearMap.comp_sub, mul_assoc]
  exact (hx _).trans
    (mul_le_mul_of_nonneg_left (((A x).comp (L x - L a)).le_opNorm z) hk.le)

end Recovery

universe u

variable {M E H : Type*} {W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [IsManifold I ∞ M] {e : M → W} [FiniteDimensional ℝ E]

section One

variable {J : Type u} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [FiniteDimensional ℝ J] {p : M → J → M}

omit [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- Joint continuity and the test bounds imply operator-norm continuity
of the observed derivatives at zero. -/
theorem observed_continuous (hp : RegularPlaques I p W) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hc : ∀ x, ∀ z ∈ ball 0 1, ContinuousAt (uncurry p) (x, z)) :
    Continuous (fun x ↦ fderiv ℝ (e ∘ p x) 0) := by
  let := FiniteDimensional.proper ℝ J
  choose! A hA using hp.tests e he
  have hd : DensePlaques (fun x ↦ e ∘ p x) univ (ball 0 1) A := by
    refine DensePlaques.of_continuousAt dense_univ isOpen_ball (fun x z hz ↦ ?_)
      (fun x _ z hz ↦ ?_) (fun j hj x _ z hz ↦ hA j hj x z hz)
    · exact he.continuous.continuousAt.comp (g := e) (f := uncurry p) (hc x z hz)
    · exact contMDiffAt_iff_contDiffAt.mp ((he _).comp _ (hp.smooth x z hz))
  exact hd.continuous_fderiv (mem_ball_self one_pos)

theorem chart_column_continuous (hp : RegularPlaques I p W) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (hc : ∀ x, ∀ z ∈ ball 0 1, ContinuousAt (uncurry p) (x, z)) (a : M) :
    ContinuousAt (fun x ↦
      ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).continuousLinearMapAt ℝ x).comp
        (centerTangent I (p x) (hp.center x))) a := by
  let f := e ∘ (extChartAt I a).symm
  let A := fun x ↦ fderiv ℝ f (extChartAt I a x)
  have hA : ContinuousAt A a :=
    ((smooth_in_source_chart he a).continuousAt_fderiv (by simp)).comp
      (continuousAt_extChartAt (I := I) a)
  obtain ⟨K, hk, h⟩ := derivative_bounds_near (smooth_in_source_chart he a)
    (injective_in_source_chart he a (hi a))
  apply continuous_column hA (observed_continuous hp he hc).continuousAt _ hk
  · filter_upwards [(continuousAt_extChartAt (I := I) a).eventually h] with x hx
    exact fun z ↦ (hx z).2
  filter_upwards [chart_source_mem_nhds H a] with x hx
  ext z
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hx]
  have hx' : x ∈ (extChartAt I a).source := by simpa using hx
  exact (derivative_in_source_chart he a hx' _).trans
    (centerTangent_test (hp.center x) (hp.smooth _ _ (mem_ball_self one_pos)) he z)

end One


end SmoothDynamics.RankOne.Coarse
