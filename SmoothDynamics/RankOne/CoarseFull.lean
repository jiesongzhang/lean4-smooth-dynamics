/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseJoint

/-!
# A uniform full atlas from pointwise direct sums

Apply compactness to the linear assembly map observed in the ambient
space. Its inverse lower bound and the upper immersion bound recover
the full parameters uniformly.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

universe u

variable {M E H : Type*} {W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [IsManifold I ∞ M] {e : M → W} [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] {ι : Type*} [Fintype ι] {J : ι → Type u}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, FiniteDimensional ℝ (J i)] {p : ∀ i, M → J i → M}

/-- The original charts are jointly continuous and their tangent maps
give a pointwise direct sum. There is no bound or continuity assumption
on the linear splitting. -/
structure Initial (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (e : M → W) (p : ∀ i, M → J i → M) : Prop where
  observe : ContMDiff I 𝓘(ℝ, W) ∞ e
  immersion : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)
  regular : ∀ i, RegularPlaques I (p i) W
  joint : ∀ i x, ∀ z ∈ ball 0 1, ContinuousAt (uncurry (p i)) (x, z)
  bijective : ∀ x, Bijective (assembleFrame J (fun i ↦ plaqueColumns regular i x))

theorem Initial.full (D : Initial I e p) : FullPlaques I e p := by
  refine ⟨D.observe, D.immersion, D.regular, ?_, fun a i ↦
    chart_column_continuous (D.regular i) D.observe D.immersion (D.joint i) a⟩
  let A := fun x ↦ assembleFrame J (fun i ↦ plaqueColumns D.regular i x)
  let B := fun x ↦ (mfderiv I 𝓘(ℝ, W) e x).comp (A x)
  have h (x : M) (v : ∀ i, J i) :
      B x v = ∑ i, fderiv ℝ (e ∘ p i x) 0 (v i) := by
    unfold B A
    rw [ContinuousLinearMap.comp_apply, assembleFrame_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact centerTangent_test ((D.regular i).center x)
      ((D.regular i).smooth _ _ (mem_ball_self one_pos)) D.observe _
  have hc : Continuous (fun q : M × (∀ i, J i) ↦ B q.1 q.2) := by
    simp only [h]
    apply continuous_finsetSum
    intro i _
    exact ((observed_continuous (D.regular i) D.observe (D.joint i)).comp
      continuous_fst).clm_apply ((continuous_apply i).comp continuous_snd)
  have hi (x) : Injective (B x) := (D.immersion x).comp (D.bijective x).1
  obtain ⟨K, hK, hk⟩ := compact_uniform_lower (L := B) hc hi
  obtain ⟨C, hC, hc'⟩ := compact_immersion_bounds D.observe D.immersion
  refine ⟨fun x ↦ (D.bijective x).1, K * C, mul_nonneg hK.le hC.le, fun x z ↦ ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, A x v = z := (D.bijective x).2 z
  refine ⟨v, (assembleFrame_apply _ _ _).symm.trans hv, fun i ↦ ?_⟩
  apply (norm_le_pi_norm v i).trans
  apply (hk x v).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  change ‖mfderiv I 𝓘(ℝ, W) e x (A x v)‖ ≤ _
  rw [hv]
  exact (hc' x z).1


end SmoothDynamics.RankOne.Coarse
