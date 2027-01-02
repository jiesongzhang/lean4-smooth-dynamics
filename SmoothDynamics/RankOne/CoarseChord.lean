/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseOriginal
public import SmoothDynamics.RankOne.ImmersionBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chords in a compact family of immersed leaves

On every bounded parameter disk, a continuous family of injective
immersions with continuous first derivative has a uniform lower
Lipschitz bound. The constants may deteriorate as the disk grows.
-/

@[expose] public section

open Filter Function Set Topology Metric
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

variable {X J W : Type*} [TopologicalSpace X] [NormedAddCommGroup J]
    [NormedSpace ℝ J] [FiniteDimensional ℝ J] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : X → J → W}

private theorem near_diagonal (hf : ∀ x, Differentiable ℝ (f x))
    (hd : Continuous (fun p : X × J ↦ fderiv ℝ (f p.1) p.2)) (x : X) (a : J)
    (hi : Injective (fderiv ℝ (f x) a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : X × J × J in 𝓝 (x, a, a),
      ‖p.2.1 - p.2.2‖ ≤ C * ‖f p.1 p.2.1 - f p.1 p.2.2‖ := by
  let D := fderiv ℝ (f x) a
  obtain ⟨K, hK, hk⟩ := lower_constant hi
  let ε := (2 * K)⁻¹
  have he : 0 < ε := by unfold ε; positivity
  have hs : ∀ᶠ p : X × J in 𝓝 (x, a), ‖D - fderiv ℝ (f p.1) p.2‖ < ε :=
    (continuous_const.sub hd).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa only [Pi.sub_apply, D, sub_self, norm_zero] using he))
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [prod_mem_nhds hU (prod_mem_nhds (ball_mem_nhds a hr) (ball_mem_nhds a hr))]
    with p hp
  let g := fun z ↦ D z - f p.1 z
  have hg (z : J) : HasFDerivAt g (D - fderiv ℝ (f p.1) z) z :=
    D.hasFDerivAt.sub (hf p.1 z).hasFDerivAt
  have hb (z : J) (hz : z ∈ ball a r) : ‖fderiv ℝ g z‖ ≤ ε := by
    rw [(hg z).fderiv]
    exact (show ‖D - fderiv ℝ (f p.1) z‖ < ε from h (a := (p.1, z)) ⟨hp.1, hsub hz⟩).le
  have ht := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hg z).differentiableAt) hb hp.2.2 hp.2.1
  dsimp only [g] at ht
  rw [sub_sub_sub_comm, ← map_sub] at ht
  have hu := (norm_le_norm_sub_add (D (p.2.1 - p.2.2))
    (f p.1 p.2.1 - f p.1 p.2.2)).trans (add_le_add ht (le_refl _))
  have hw : 2 * K * ε = 1 := mul_inv_cancel₀ (by positivity)
  have hm : 2 * K * (ε * ‖p.2.1 - p.2.2‖) = ‖p.2.1 - p.2.2‖ := by
    rw [← mul_assoc, hw, one_mul]
  linarith only [(hk _).trans (mul_le_mul_of_nonneg_left hu hK.le), hm]

/-- On each bounded disk, ambient chords control parameter differences
uniformly over the whole family. -/
theorem lower_chord [CompactSpace X] (hc : Continuous (uncurry f))
    (hf : ∀ x, Differentiable ℝ (f x))
    (hd : Continuous (fun p : X × J ↦ fderiv ℝ (f p.1) p.2))
    (hi : ∀ x a, Injective (fderiv ℝ (f x) a)) (hj : ∀ x, Injective (f x)) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∀ u : J, ‖u‖ ≤ r → ∀ v : J, ‖v‖ ≤ r →
      ‖u - v‖ ≤ C * ‖f x u - f x v‖ := by
  let := FiniteDimensional.proper ℝ J
  let a := fun p : X × J × J ↦ ‖p.2.1 - p.2.2‖
  let b := fun p : X × J × J ↦ ‖f p.1 p.2.1 - f p.1 p.2.2‖
  have ha : Continuous a := (continuous_snd.fst.sub continuous_snd.snd).norm
  have hb : Continuous b := ((hc.comp (continuous_fst.prodMk continuous_snd.fst)).sub
    (hc.comp (continuous_fst.prodMk continuous_snd.snd))).norm
  have loc (p : X × J × J) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in 𝓝 p, a q ≤ C * b q := by
    obtain ⟨x, u, v⟩ := p
    by_cases h : u = v
    · subst v
      exact near_diagonal hf hd x u (hi x u)
    have hp : 0 < b (x, u, v) := norm_pos_iff.mpr (sub_ne_zero.mpr (fun hEq ↦ h (hj x hEq)))
    let C := a (x, u, v) / b (x, u, v) + 1
    have h' : a (x, u, v) < C * b (x, u, v) := (div_lt_iff₀ hp).mp (lt_add_one _)
    have hC : 0 < C := pos_of_mul_pos_left
      ((show 0 ≤ a (x, u, v) from norm_nonneg _).trans_lt h') hp.le
    exact ⟨C, hC, (ha.continuousAt.eventually_lt
      (continuousAt_const.mul hb.continuousAt) h').mono fun _ hh ↦ hh.le⟩
  let S := (univ : Set X) ×ˢ (closedBall (0 : J) r ×ˢ closedBall (0 : J) r)
  have hs : IsCompact S := isCompact_univ.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have H : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S, a p ≤ C * b p := by
    apply hs.induction_on (p := fun s ↦ ∃ C : ℝ, 0 < C ∧ ∀ p ∈ s, a p ≤ C * b p)
    · exact ⟨1, one_pos, by simp⟩
    · rintro s t hst ⟨C, hC, h⟩
      exact ⟨C, hC, fun p hp ↦ h p (hst hp)⟩
    · rintro s t ⟨C, hC, h⟩ ⟨D, _, h'⟩
      refine ⟨max C D, lt_max_of_lt_left hC, fun p hp ↦ ?_⟩
      rcases hp with hp | hp
      · exact (h p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · exact (h' p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · intro p _
      obtain ⟨C, hC, h⟩ := loc p
      exact ⟨{q | a q ≤ C * b q}, nhdsWithin_le_nhds h, C, hC, fun _ hq ↦ hq⟩
  obtain ⟨C, hC, h⟩ := H
  exact ⟨C, hC, fun x u hu v hv ↦ h (x, u, v)
    ⟨mem_univ _, by rwa [mem_closedBall, dist_zero_right],
      by rwa [mem_closedBall, dist_zero_right]⟩⟩

end SmoothDynamics.RankOne.Coarse
