/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformInverse
public import SmoothDynamics.RankOne.UniformLinearCompletion
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Choose

/-!
# Uniform smoothness through an immersion

Given a compact family of immersions, project the target onto a copy
of the parameter space near each index. The projected maps have a
common inverse radius and all inverse derivatives are bounded. This
allows us to read smoothness from the ambient plaque coordinates.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E Y V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Centering a family preserves all its uniform bounds up to constants. -/
theorem UniformlySmooth.increments {f : ι → E → Y} (h : UniformlySmooth f) :
    UniformlySmooth (fun i x ↦ f i x - f i 0) := by
  have hz : UniformlySmooth (fun i (_ : E) ↦ f i 0) :=
    h.comp (UniformlySmooth.linear (0 : E →L[ℝ] E)) (fun _ ↦ rfl)
  exact h.sub hz

variable [TopologicalSpace ι] [CompactSpace ι]
  [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]

/-- Choose uniformly bounded projections which are uniformly injective
on the corresponding tangent images. -/
theorem uniform_linear_restriction {L : ι → V →L[ℝ] Y}
    (hc : Continuous L) (hi : ∀ i, Injective (L i)) :
    ∃ (R : ι → Y →L[ℝ] V) (K : ℝ), 0 < K ∧ (∀ i, ‖R i‖ ≤ K) ∧
      ∀ i v, ‖v‖ ≤ K * ‖R i (L i v)‖ := by
  let P (i : ι) (C : ℝ) := ∃ R : Y →L[ℝ] V, ‖R‖ ≤ C ∧ ∀ v, ‖v‖ ≤ C * ‖R (L i v)‖
  have hm (i) : Monotone (P i) := by
    rintro a b hab ⟨R, hR, hv⟩
    exact ⟨R, hR.trans hab,
      fun v ↦ (hv v).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩
  have hl (i) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in 𝓝 i, P j C := by
    obtain ⟨R, hR⟩ :=
      ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (hi i)
    let G := fun j ↦ R.comp (L j)
    have hG : Continuous G := continuous_const.clm_comp hc
    have hinj : Injective (G i) := by
      intro x y h
      change R (L i x) = R (L i y) at h
      rwa [hR x, hR y] at h
    obtain ⟨K, hK, hk⟩ := compact_lower_at_injective hG hinj
    refine ⟨max K ‖R‖, lt_max_of_lt_left hK, ?_⟩
    filter_upwards [hk] with j hj
    exact ⟨R, le_max_right _ _, fun v ↦ (hj v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  obtain ⟨K, hK, hk⟩ := compact_bound_of_local hm hl
  choose R hR h using hk
  exact ⟨R, K, hK, hR, h⟩

/-- Smoothness detected by a compact family of parametrized immersions.
The unknown maps need only tend uniformly to the centers. -/
theorem UniformlySmooth.of_immersion {q : ι → V → Y} {f : ι → E → V}
    (h : UniformlySmooth (fun i ↦ q i ∘ f i)) (hf : UniformSmall f)
    (hq : UniformlySmooth q) (hc : Continuous (fun i ↦ fderiv ℝ (q i) 0))
    (hi : ∀ i, Injective (fderiv ℝ (q i) 0)) :
    UniformlySmooth f := by
  obtain ⟨R, K, hK, hR, hl⟩ := uniform_linear_restriction hc hi
  have hr := UniformlySmooth.linear_family R hK hR
  let g := fun i v ↦ R i (q i v - q i 0)
  have hg : UniformlySmooth g := hr.comp hq.increments (fun _ ↦ sub_self _)
  have hz (i) : g i 0 = 0 := by simp [g]
  have hb (i v) : ‖v‖ ≤ K * ‖fderiv ℝ (g i) 0 v‖ := by
    have hd := ((hq.at_zero i).differentiableAt (by simp)).hasFDerivAt.sub_const (q i 0)
    have hd' : HasFDerivAt (g i) _ 0 := (R i).hasFDerivAt.comp 0 hd
    rw [hd'.fderiv]
    exact hl i v
  obtain ⟨e, he⟩ := hg.local_inverse hz hK hb
  have hqf : UniformlySmooth (fun i x ↦ q i (f i x) - q i 0) := by
    simpa only [comp_apply, hf.zero] using h.increments
  have hgf : UniformlySmooth (fun i ↦ g i ∘ f i) :=
    hr.comp hqf (fun i ↦ by simp [hf.zero])
  exact (he.smooth.comp hgf (fun i ↦ by simp [hf.zero, hz])).congr (he.left.comp hf)

end SmoothDynamics.RankOne
