/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformNear
public import SmoothDynamics.RankOne.HigherChainRule
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Choose

/-!
# Uniform estimates for families of compositions

An inner family fixing the origins maps a small common ball into the
domain of the outer family. The chain rule there involves only finitely
many of the given bounds at each order.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι κ E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace UniformlySmooth

variable {f : ι → E → F} {g : ι → F → G}

/-- Compose two families with uniform bounds on every derivative. -/
theorem comp (hg : UniformlySmooth g) (hf : UniformlySmooth f) (hz : ∀ i, f i 0 = 0) :
    UniformlySmooth (fun i ↦ g i ∘ f i) := by
  obtain ⟨s, hs, dg, bg⟩ := hg.bounds
  obtain ⟨t, ht, hmap⟩ := hf.small hz s hs
  obtain ⟨r, hr, df, bf⟩ := hf.bounds
  have h₁ {i x} (hx : x ∈ ball (0 : E) (min r t)) :=
    df i x (ball_subset_ball (min_le_left _ _) hx)
  have h₂ {i x} (hx : x ∈ ball (0 : E) (min r t)) :=
    dg i (f i x) (hmap i x (ball_subset_ball (min_le_right _ _) hx))
  refine ⟨min r t, lt_min hr ht, fun i x hx ↦
    ((h₂ (i := i) hx).comp x (h₁ hx)).contDiffWithinAt, fun k ↦ ?_⟩
  choose A hA a using bg
  choose B _ b using bf
  let C := ∑ p : OrderedFinpartition k, A p.length * ∏ j, B (p.partSize j)
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun i x hx ↦ ?_⟩
  refine (chain_rule_norm_sum k (h₂ (i := i) hx) (h₁ hx)).trans
    (le_max_of_le_right (Finset.sum_le_sum ?_))
  intro p _
  apply mul_le_mul (a p.length i _ (hmap i x (ball_subset_ball (min_le_right _ _) hx)))
    _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hA _).le
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
    b _ i x (ball_subset_ball (min_le_left _ _) hx)

/-- The product norm of a pair of derivatives is the maximum. -/
theorem prodMk {h : ι → E → G} (hf : UniformlySmooth f) (hh : UniformlySmooth h) :
    UniformlySmooth (fun i x ↦ (f i x, h i x)) := by
  obtain ⟨r, hr, df, bf⟩ := hf.bounds
  obtain ⟨s, hs, dh, bh⟩ := hh.bounds
  refine ⟨min r s, lt_min hr hs, ?_, fun k ↦ ?_⟩
  · intro i x hx
    exact ((df i x (ball_subset_ball (min_le_left _ _) hx)).prodMk
      (dh i x (ball_subset_ball (min_le_right _ _) hx))).contDiffWithinAt
  obtain ⟨A, hA, a⟩ := bf k
  obtain ⟨B, _, b⟩ := bh k
  refine ⟨max A B, lt_max_of_lt_left hA, fun i x hx ↦ ?_⟩
  have hx₁ := ball_subset_ball (min_le_left r s) hx
  have hx₂ := ball_subset_ball (min_le_right r s) hx
  rw [iteratedFDeriv_prodMk (df i x hx₁) (dh i x hx₂) (by simp),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (a i x hx₁) (b i x hx₂)

theorem sub {h : ι → E → F} (hf : UniformlySmooth f) (hh : UniformlySmooth h) :
    UniformlySmooth (fun i ↦ f i - h i) := by
  obtain ⟨r, hr, df, bf⟩ := hf.bounds
  obtain ⟨s, hs, dh, bh⟩ := hh.bounds
  refine ⟨min r s, lt_min hr hs, ?_, fun k ↦ ?_⟩
  · intro i x hx
    exact ((df i x (ball_subset_ball (min_le_left _ _) hx)).sub
      (dh i x (ball_subset_ball (min_le_right _ _) hx))).contDiffWithinAt
  obtain ⟨A, hA, a⟩ := bf k
  obtain ⟨B, hB, b⟩ := bh k
  refine ⟨A + B, add_pos hA hB, fun i x hx ↦ ?_⟩
  have hx₁ := ball_subset_ball (min_le_left r s) hx
  have hx₂ := ball_subset_ball (min_le_right r s) hx
  rw [iteratedFDeriv_sub_apply ((df i x hx₁).of_le (by simp)) ((dh i x hx₂).of_le (by simp))]
  exact (norm_sub_le ..).trans (add_le_add (a i x hx₁) (b i x hx₂))

/-- A uniformly bounded family of linear maps is uniformly smooth. -/
theorem linear_family (L : ι → E →L[ℝ] F) {K : ℝ} (hK : 0 < K) (h : ∀ i, ‖L i‖ ≤ K) :
    UniformlySmooth (fun i ↦ ⇑(L i)) := by
  refine ⟨1, zero_lt_one, fun i ↦ (L i).contDiff.contDiffOn,
    fun k ↦ ⟨K, hK, fun i x hx ↦ ?_⟩⟩
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    rw [mem_ball, dist_zero_right] at hx
    exact ((L i).le_of_opNorm_le (h i) x).trans (mul_le_of_le_one_right hK.le hx.le)
  | succ k =>
    have hL : fderiv ℝ (L i) = fun _ : E ↦ L i := funext fun _ ↦ (L i).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hL]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using h i
    | succ j =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact hK.le

theorem linear (L : E →L[ℝ] F) : UniformlySmooth (fun _ : ι ↦ ⇑L) :=
  linear_family (fun _ ↦ L) (lt_max_of_lt_left zero_lt_one) fun _ ↦ le_max_right _ _

/-- Restriction to a uniformly smooth family of centered curves. -/
theorem along {H : ι → F → G} {γ : ι → ℝ → F} (hH : UniformlySmooth H)
    (hγ : UniformlySmooth γ) (hz : ∀ i, γ i 0 = 0) :
    ∃ R : ℝ, 0 < R ∧ (∀ i, ContDiffOn ℝ ∞ (H i ∘ γ i) (Set.Ioo (-R) R)) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ i, ∀ t ∈ Set.Ioo (-R) R, ‖iteratedFDeriv ℝ k (H i ∘ γ i) t‖ ≤ C := by
  simpa only [UniformlySmooth, Real.ball_eq_Ioo, zero_sub, zero_add] using hH.comp hγ hz

end UniformlySmooth

end SmoothDynamics.RankOne
