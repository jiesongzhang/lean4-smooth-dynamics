/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CurveFrame
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lipschitz control by moving along a spanning family

A single pass along the columns of a nearby frame covers at least
half the distance to the target. Minimizing a penalized distance
on a compact ball turns this improvement into a Lipschitz bound.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.FrameFamily

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {U : Set E}

omit [NormedSpace ℝ F] in
private theorem walk (G : SpanningCurves U d) {x : E} {f : E → F} (w : Fin d → ℝ)
    {a b c : ℝ} (ha : 0 ≤ a)
    (step : ∀ y, dist y x ≤ d * a → ∀ i : Fin d,
      dist (G.arc y i (w i)) y ≤ a ∧
      dist (G.arc y i (w i)) (y + w i • G.frame x (Pi.single i 1)) ≤ b ∧
      dist (f (G.arc y i (w i))) (f y) ≤ c) (s : Finset (Fin d)) :
    ∃ y, dist y x ≤ s.card * a ∧
      dist y (x + ∑ i ∈ s, w i • G.frame x (Pi.single i 1)) ≤ s.card * b ∧
      dist (f y) (f x) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y, hy, h, hf⟩ := ih
    have hn : (s.card : ℝ) ≤ d := by
      exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin d)
    obtain ⟨h₁, h₂, h₃⟩ := step y (hy.trans (mul_le_mul_of_nonneg_right hn ha)) i
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_comm (w i • G.frame x (Pi.single i 1)), ← add_assoc x]
    refine ⟨G.arc y i (w i), ?_, ?_, ?_⟩
    · exact (dist_triangle _ y _).trans ((add_le_add h₁ hy).trans_eq (by ring))
    · refine (dist_triangle _ (y + w i • G.frame x (Pi.single i 1)) _).trans ?_
      rw [dist_add_right]
      exact (add_le_add h₂ h).trans_eq (by ring)
    · exact (dist_triangle _ (f y) _).trans ((add_le_add h₃ hf).trans_eq (by ring))

variable {ι : Type*} (G : FrameFamily ι U d)

/-- A single pass along the frame reduces the remaining distance
by a factor of two, uniformly for nearby starting points. -/
theorem halve_distance {f : ι → E → F} (hf : G.Along f) {a : E} {ρ : ℝ}
    (hρ : 0 < ρ) (ha : ball a ρ ⊆ U) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ j, ∀ x ∈ ball a (ρ / 2), ∀ z : E, dist x z < δ →
      ∃ y, dist y z ≤ dist x z / 2 ∧ dist (f j y) (f j x) ≤ C * dist x z := by
  obtain ⟨R₁, L, hR₁, hL, hmove⟩ := G.arc_movement
  obtain ⟨R₂, B, hR₂, hB, hv⟩ := G.variation hf
  obtain ⟨R₃, D, hR₃, hD, hframe⟩ := G.frozen_frame (d * L) (by positivity)
  have hK := G.K_pos
  have ht : ContinuousAt (fun t : ℝ ↦ G.K * t) 0 := continuousAt_const.mul continuousAt_id
  have ht' : ContinuousAt (fun t : ℝ ↦ (d : ℝ) * (L * (G.K * t))) 0 :=
    continuousAt_const.mul (continuousAt_const.mul ht)
  have hu : ContinuousAt (fun t : ℝ ↦ (d : ℝ) * D * G.K * (G.K * t) ^ G.η) 0 :=
    continuousAt_const.mul (ht.rpow_const (.inr G.pos.le))
  have hs : ∀ᶠ t : ℝ in 𝓝 0, G.K * t < R₁ ∧ G.K * t < R₂ ∧ G.K * t < R₃ ∧
      (d : ℝ) * (L * (G.K * t)) < ρ / 2 ∧ (d : ℝ) * D * G.K * (G.K * t) ^ G.η < 1 / 2 :=
    (ht.eventually (gt_mem_nhds (by simpa using hR₁))).and
      ((ht.eventually (gt_mem_nhds (by simpa using hR₂))).and
        ((ht.eventually (gt_mem_nhds (by simpa using hR₃))).and
          ((ht'.eventually (gt_mem_nhds (by simp [hρ]))).and
            (hu.eventually (gt_mem_nhds (by simp [Real.zero_rpow G.pos.ne']))))))
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp hs
  refine ⟨δ, d * B * G.K + 1, hδ, by positivity, fun j x hx z hxz ↦ ?_⟩
  by_cases he : x = z
  · subst z
    exact ⟨x, by simp⟩
  have hdist := dist_pos.mpr he
  obtain ⟨h₁, h₂, h₃, hstay, hhalf⟩ :=
    hs (y := dist x z) (by simpa using hxz)
  let r := G.K * dist x z
  have hr : 0 < r := mul_pos hK hdist
  have inside (y : E) (hy : dist y x ≤ d * (L * r)) : y ∈ U := by
    apply ha
    rw [mem_ball] at hx ⊢
    exact (dist_triangle _ x _).trans_lt (by linarith [hy.trans_lt hstay])
  have hxU := inside x (by rw [dist_self]; positivity)
  obtain ⟨w, hw, heq⟩ := (G.curves j).coordinates hxU (z - x)
  rw [← dist_eq_norm, dist_comm z x] at hw
  have hw' (i) : |w i| ≤ G.K * dist x z := (hw i).trans
    (mul_le_mul_of_nonneg_right (G.bounded j) dist_nonneg)
  have step (y : E) (hy : dist y x ≤ d * (L * r)) (i : Fin d) :
      dist ((G.curves j).arc y i (w i)) y ≤ L * r ∧
      dist ((G.curves j).arc y i (w i)) (y + w i • (G.curves j).frame x (Pi.single i 1)) ≤
        D * r ^ (1 + G.η) ∧
      dist (f j ((G.curves j).arc y i (w i))) (f j y) ≤ B * r := by
    have hyU := inside y hy
    refine ⟨(hmove j y hyU i _ ((hw' i).trans_lt h₁)).trans
      (mul_le_mul_of_nonneg_left (hw' i) hL.le), ?_, ?_⟩
    · rw [dist_eq_norm]
      exact hframe j x hxU y hyU r ⟨hr, h₃⟩ (by rwa [mul_assoc]) i (w i) (hw' i)
    · rw [dist_eq_norm]
      exact (hv j y hyU i _ ((hw' i).trans_lt h₂)).trans
        (mul_le_mul_of_nonneg_left (hw' i) hB.le)
  obtain ⟨y, _, hy, hy'⟩ := walk (G.curves j) w (by positivity) step Finset.univ
  rw [heq, add_sub_cancel, Finset.card_univ, Fintype.card_fin] at hy
  rw [Finset.card_univ, Fintype.card_fin] at hy'
  refine ⟨y, hy.trans ?_, hy'.trans ?_⟩
  · rw [Real.rpow_add hr, Real.rpow_one]
    change (d : ℝ) * D * G.K * r ^ G.η < 1 / 2 at hhalf
    unfold r at *
    linarith only [mul_lt_mul_of_pos_right hhalf hdist]
  · unfold r
    linarith only [hdist]

/-- The distance improvement implies a genuine Lipschitz estimate.
The minimum is attained since the domain is finite dimensional. -/
theorem local_lipschitz [FiniteDimensional ℝ E] {f : ι → E → F}
    (hc : ∀ j, ContinuousOn (f j) U)
    (hf : G.Along f) {a : E} (ha : U ∈ 𝓝 a) :
    ∃ b L : ℝ, 0 < b ∧ 0 < L ∧ ∀ j, ∀ x ∈ ball a b, ∀ z ∈ ball a b,
      ‖f j x - f j z‖ ≤ L * ‖x - z‖ := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨ρ, hρ, hU⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨δ, C, hδ, hC, hmove⟩ := G.halve_distance hf hρ hU
  let b := min (ρ / 8) (δ / 4)
  let L := 2 * C + 1
  refine ⟨b, L, by unfold b; positivity, by unfold L; positivity, ?_⟩
  intro j x hx z hz
  rw [mem_ball] at hx hz
  have hb : b ≤ ρ / 8 := min_le_left _ _
  have hb' : b ≤ δ / 4 := min_le_right _ _
  have hxz : dist x z < 2 * b := by
    have h := dist_triangle x a z
    rw [dist_comm a z] at h
    linarith
  let T := closedBall z (dist x z)
  have inside : T ⊆ ball a (ρ / 2) := by
    intro w hw
    rw [mem_ball]
    have hw' : dist w z ≤ dist x z := hw
    exact (dist_triangle _ z _).trans_lt (by linarith)
  have hsub : T ⊆ U := inside.trans ((ball_subset_ball (by linarith : ρ / 2 ≤ ρ)).trans hU)
  let g := fun w ↦ dist (f j w) (f j x) + L * dist w z
  have cg : ContinuousOn g T := by
    simp only [g, dist_eq_norm]
    exact (((hc j).mono hsub).sub continuousOn_const).norm.add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).norm)
  have hxT : x ∈ T := mem_closedBall.mpr le_rfl
  obtain ⟨w, hw, hmin⟩ := (isCompact_closedBall z (dist x z)).exists_isMinOn ⟨x, hxT⟩ cg
  have hwz : w = z := by
    by_contra he
    have hw' : dist w z ≤ dist x z := hw
    have hpos := dist_pos.mpr he
    obtain ⟨y, hy, hfy⟩ := hmove j w (inside hw) z (by linarith)
    have hyT : y ∈ T := show dist y z ≤ dist x z by linarith
    have hg : g w ≤ g y := hmin hyT
    have ht := dist_triangle (f j y) (f j w) (f j x)
    have hl := mul_le_mul_of_nonneg_left hy (show 0 ≤ L by unfold L; positivity)
    unfold g L at hg
    unfold L at hl
    linarith only [hg, ht, hl, hfy, hpos]
  subst w
  have hfinal : g z ≤ g x := hmin hxT
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (f j x) (f j z)]
  simpa only [g, dist_self, mul_zero, add_zero, zero_add] using hfinal

end SmoothDynamics.RankOne.FrameFamily
