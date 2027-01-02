/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Anosov
public import SmoothDynamics.RankOne.ImmersionBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Recovering a contracting component by backward iteration

Pull the input vector back, apply contraction there and use invariance
of the projection. This gives a lower bound on the size of the backward
iterate, valid also in the presence of a large complementary component.
-/

@[expose] public section

open Bundle Function Filter Set Topology Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : Equiv.Perm M} {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}

/-- The size of a contracting component is controlled by pulling back
the whole vector and applying the forward contraction estimate. -/
theorem pullback_rate (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ f.symm)
    (hp : IntertwinesIterates f (tangentIterates I f) P)
    (hc : ContractsField f (tangentIterates I f) P) :
    ∃ A q : ℝ, 0 ≤ A ∧ 0 < q ∧ q < 1 ∧ ∀ n x (v : TangentSpace I x),
      ‖P x v‖ ≤ A * q ^ n * ‖mfderiv I I (f.symm^[n]) x v‖ := by
  obtain ⟨A, q, hA, hq, hq', h⟩ := hc
  refine ⟨A, q, hA, hq, hq', fun n x v ↦ ?_⟩
  have hfg : f^[n] ∘ f.symm^[n] = id := funext (f.symm.leftInverse_symm.iterate n)
  have hder := mfderiv_comp x ((hf.iterate n).mdifferentiable (by simp) (f.symm^[n] x))
    ((hg.iterate n).mdifferentiable (by simp) x)
  have hb := h n (f.symm^[n] x) (mfderiv I I (f.symm^[n]) x v)
  rw [hp n] at hb
  unfold tangentIterates at hb
  have hdx := DFunLike.congr_fun hder v
  rw [ContinuousLinearMap.comp_apply] at hdx
  rw [← hdx] at hb
  change ‖P ((f^[n] ∘ f.symm^[n]) x) (mfderiv I I (f^[n] ∘ f.symm^[n]) x v)‖ ≤ _ at hb
  rw [hfg, mfderiv_id] at hb
  exact hb


/-- Every sufficiently long inverse iterate observed through an immersion dominates
the chosen component, with arbitrarily large prescribed factor. -/
theorem eventually_observed_pullback (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ f.symm)
    (hp : IntertwinesIterates f (tangentIterates I f) P)
    (hc : ContractsField f (tangentIterates I f) P)
    {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e) {D : ℝ}
    (hb : ∀ y, ∀ v : TangentSpace I y, ‖v‖ ≤ D * ‖mfderiv I 𝓘(ℝ, W) e y v‖)
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ x (v : TangentSpace I x),
      K * ‖P x v‖ ≤ ‖mfderiv I 𝓘(ℝ, W) (e ∘ f.symm^[n]) x v‖ := by
  obtain ⟨A, q, ha, hq, hq', h⟩ := pullback_rate hf hg hp hc
  have ht : Tendsto (fun n : ℕ ↦ K * (A * q ^ n) * D) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul A).const_mul
      K).mul_const D
  filter_upwards [ht.eventually_le_const one_pos] with n hn x v
  rw [mfderiv_comp x (he.mdifferentiable (by simp) _)
    ((hg.iterate n).mdifferentiable (by simp) x), ContinuousLinearMap.comp_apply]
  refine (mul_le_mul_of_nonneg_left (h n x v) hK).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hb _ _) (by positivity : 0 ≤ K * (A * q ^ n))).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

/-- A fixed inverse iterate observed through an immersion dominates
the chosen component, with arbitrarily large prescribed factor. -/
theorem observed_pullback (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ f.symm)
    (hp : IntertwinesIterates f (tangentIterates I f) P)
    (hc : ContractsField f (tangentIterates I f) P)
    {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e) {D : ℝ}
    (hb : ∀ y, ∀ v : TangentSpace I y, ‖v‖ ≤ D * ‖mfderiv I 𝓘(ℝ, W) e y v‖)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ n : ℕ, ∀ x (v : TangentSpace I x),
      K * ‖P x v‖ ≤ ‖mfderiv I 𝓘(ℝ, W) (e ∘ f.symm^[n]) x v‖ := by
  exact (eventually_observed_pullback hf hg hp hc he hb hK).exists

end SmoothDynamics.RankOne
