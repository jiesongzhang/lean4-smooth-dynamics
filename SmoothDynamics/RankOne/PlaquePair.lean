/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ChartFamily
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One target ball for both children of a plaque

On a smaller ball the retraction stays inside the source chart and
the oblique linear projection stays inside the target chart. Only
then can the forward intertwining identity be inverted. The same
radius works for the image and the zero fiber at all centers.
-/

@[expose] public section

open Metric Function Set
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {d : Set X} {v : X → E → E} {C : ℕ → ℝ}

/-- Uniform straightening, with a common inverse defined beyond the
ball on which the intertwining formula is asserted. The straightened
children are the fixed space and kernel of the linear projection. -/
theorem DensePlaques.uniform_children (P : DensePlaques v d (ball 0 1) C)
    (hfix : ∀ x ∈ d, v x 0 = 0)
    (hid : ∀ x ∈ d, ∀ z ∈ ball 0 1, v x (v x z) = v x z) :
    ∃ (s t : ℝ) (e : X → E → E) (B : ℕ → ℝ), 0 < s ∧ s < t ∧ t < 1 ∧
      DensePlaques e d (ball 0 t) B ∧ ∀ i : X,
        let L := fderiv ℝ (v i) 0
        e i 0 = 0 ∧ EqOn (retractChart (v i) L ∘ e i) id (ball 0 t) ∧
        ∀ y ∈ ball 0 s, L y ∈ ball 0 t ∧ v i (e i y) = e i (L y) ∧
          (v i (e i y) = e i y ↔ L y = y) ∧ (v i (e i y) = 0 ↔ L y = 0) := by
  obtain ⟨r, e, B, hr, hr₁, hD, he⟩ := P.uniform_chart_pair hfix hid
  let M := |C 1|
  have hM : 0 ≤ M := abs_nonneg _
  obtain ⟨s, hs, ht⟩ := exists_between
    (show 0 < min (r / 2) (r / 2 / (M + 1)) by positivity)
  obtain ⟨hsr, hsm⟩ := lt_min_iff.mp ht
  have hms := (lt_div_iff₀ (show 0 < M + 1 by positivity)).mp hsm
  refine ⟨s, r / 2, e, B, hs, hsr, (half_lt_self hr).trans hr₁, hD, ?_⟩
  intro i
  let L := fderiv ℝ (v i) 0
  let f := retractChart (v i) L
  obtain ⟨hm, hinv, hl⟩ := he i
  have hi : InjOn f (closedBall 0 r) := by
    intro z hz w hw heq
    have h := hl z hz w hw
    change ‖z - w‖ ≤ 2 * ‖f z - f w‖ at h
    rw [heq, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have h0 : (0 : E) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨hv0, hp⟩ := (P.tangent_projections h0 hfix hid).2 i
  have hf0 : f 0 = 0 := by simp [f, retractChart, hv0]
  have he0 : e i 0 = 0 := by
    have hz : (0 : E) ∈ ball 0 (r / 2) := mem_ball_self (half_pos hr)
    exact hi (ball_subset_closedBall (hm hz)) (mem_closedBall_self hr.le)
      ((show f (e i 0) = 0 from hinv hz).trans hf0.symm)
  have hb (z : E) (hz : z ∈ ball 0 1) : ‖fderiv ℝ (v i) z‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one]
    exact ((P.smooth_with_bounds i z hz).2 1 zero_lt_one).trans (le_abs_self _)
  refine ⟨he0, hinv, ?_⟩
  intro y hy
  have hy' := ball_subset_ball hsr.le hy
  have hfy : f (e i y) = y := hinv hy'
  have hnorm : M * ‖y‖ < r / 2 := by
    rw [mem_ball, dist_zero_right] at hy
    have h := mul_le_mul_of_nonneg_left hy.le hM
    linarith only [h, hms, hs]
  have hLy : L y ∈ ball 0 (r / 2) := by
    rw [mem_ball, dist_zero_right]
    exact (L.le_of_opNorm_le (hb _ h0) y).trans_lt hnorm
  have hez := ball_subset_closedBall (hm hy')
  have hsize : ‖e i y‖ ≤ 2 * ‖y‖ := by
    have h := hl _ hez 0 (mem_closedBall_self hr.le)
    change ‖e i y - 0‖ ≤ 2 * ‖f (e i y) - f 0‖ at h
    rwa [sub_zero, hf0, hfy, sub_zero] at h
  have hz := closedBall_subset_ball hr₁ hez
  have hv : v i (e i y) ∈ closedBall 0 r := by
    have h := (convex_ball (0 : E) (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z h ↦ (P.smooth_with_bounds i z h).1.differentiableAt (by simp)) hb h0 hz
    rw [hv0, sub_zero, sub_zero] at h
    rw [mem_closedBall, dist_zero_right]
    linarith only [h, mul_le_mul_of_nonneg_left hsize hM, hnorm]
  have hF : f (v i (e i y)) = L y := by
    have hret := P.idempotent hid i hz (closedBall_subset_ball hr₁ hv)
    exact (retractChart_intertwines (P := L) (fun z ↦ DFunLike.congr_fun hp z) hret).trans
      (congrArg L hfy)
  have heL : f (e i (L y)) = L y := hinv hLy
  refine ⟨hLy, hi hv (ball_subset_closedBall (hm hLy)) (hF.trans heL.symm), ?_, ?_⟩
  · exact ⟨fun h ↦ hF.symm.trans ((congrArg f h).trans hfy),
      fun h ↦ hi hv hez (hF.trans (h.trans hfy.symm))⟩
  · exact ⟨fun h ↦ hF.symm.trans ((congrArg f h).trans hf0),
      fun h ↦ hi hv (mem_closedBall_self hr.le) (hF.trans (h.trans hf0.symm))⟩

end SmoothDynamics.RankOne
