/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformComposition
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform smoothness from scalar observations

Both the common radius and the derivative bounds survive a fixed
linear map, a finite sum and assembly in a finite basis.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Apply a fixed linear observable without any centering assumption. -/
theorem UniformlySmooth.postlinear {ι : Type*} {f : ι → E → F} (hf : UniformlySmooth f)
    (L : F →L[ℝ] W) : UniformlySmooth (fun i ↦ L ∘ f i) := by
  obtain ⟨R, hR, hs, hb⟩ := hf
  refine ⟨R, hR, fun i ↦ L.contDiff.comp_contDiffOn (hs i), fun n ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hb n
  refine ⟨‖L‖ * C + 1, by positivity, fun i x hx ↦ ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left ((hs i).contDiffAt (isOpen_ball.mem_nhds hx))
    (by simp : (n : ℕ∞ω) ≤ ∞)).trans
      ((mul_le_mul_of_nonneg_left (h i x hx) (norm_nonneg _)).trans (by simp))

namespace UniformlySmooth

variable {ι : Type*} {f g : ι → E → F}

theorem add (hf : UniformlySmooth f) (hg : UniformlySmooth g) :
    UniformlySmooth (fun i ↦ f i + g i) := by
  have hn := hg.postlinear (-(ContinuousLinearMap.id ℝ F))
  simpa only [Function.comp_def, neg_apply, ContinuousLinearMap.id_apply,
    ← Pi.neg_def, sub_neg_eq_add] using hf.sub hn

theorem sum {κ : Type*} {u : κ → ι → E → F} (s : Finset κ)
    (h : ∀ k ∈ s, UniformlySmooth (u k)) :
    UniformlySmooth (fun i ↦ ∑ k ∈ s, u k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact UniformlySmooth.linear (0 : E →L[ℝ] F)
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem of_observables [FiniteDimensional ℝ F]
    (h : ∀ L : F →L[ℝ] ℝ, UniformlySmooth (fun i ↦ L ∘ f i)) : UniformlySmooth f := by
  let b := Module.finBasis ℝ F
  let L (k) : F →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp b.equivFunL.toContinuousLinearMap
  let w (k) := ContinuousLinearMap.toSpanSingleton ℝ (b k)
  have he : (fun i ↦ ∑ k, w k ∘ L k ∘ f i) = f := by
    funext i x
    simp only [Finset.sum_apply, Function.comp_apply, w, ContinuousLinearMap.toSpanSingleton_apply]
    change ∑ k, b.equivFun (f i x) k • b k = _
    rw [← b.equivFun_symm_apply, b.equivFun.symm_apply_apply]
  rw [← he]
  exact sum (u := fun k i ↦ w k ∘ L k ∘ f i) Finset.univ fun k _ ↦
    (h (L k)).postlinear (w k)

end UniformlySmooth

end SmoothDynamics.RankOne
