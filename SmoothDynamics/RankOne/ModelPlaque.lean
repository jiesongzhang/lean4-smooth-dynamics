/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Ray
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillation on a contracting ray

Write a plaque point as a model displacement from its center. The two
Hölder coordinate changes and a bound on all model powers give a common
Hölder constant on the unit ball. Keeping the operator norm of each
power instead gives the stronger oscillation estimate at the center.
Neither estimate assumes regularity of derivatives along the ray.
-/

@[expose] public section

open Function Metric Set

namespace SmoothDynamics.RankOne

variable {X J V W : Type*} [NormedAddCommGroup J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]

/-- Coordinate hypotheses for a single contracting model block.
Only the chart in the source is restricted to the unit ball. -/
structure ModelPlaque (g : X → X) (e : X → W) (p : X → J → X)
    (T : V →L[ℝ] V) where
  /-- The image of a model displacement in the marked manifold. -/
  act : X → V → X
  /-- The logarithmic displacement of a chart point. -/
  log : X → J → V
  /-- The same exponent may be chosen for both coordinate changes. -/
  θ : ℝ
  pos : 0 < θ
  lt_one : θ < 1
  centered : ∀ x, log x 0 = 0
  chart : ∀ x, ∀ u ∈ ball (0 : J) 1, act x (log x u) = p x u
  covariance : ∀ x v, g (act x v) = act (g x) (T v)
  source : ∃ L : ℝ, 0 < L ∧ ∀ x, ∀ u ∈ ball (0 : J) 1, ∀ w ∈ ball (0 : J) 1,
    ‖log x u - log x w‖ ≤ L * ‖u - w‖ ^ θ
  target : ∀ R : ℝ, 0 < R → ∃ H : ℝ, 0 ≤ H ∧ ∀ x, ∀ u : V, ‖u‖ ≤ R →
    ∀ w : V, ‖w‖ ≤ R → ‖e (act x u) - e (act x w)‖ ≤ H * ‖u - w‖ ^ θ

variable {g : X → X} {e : X → W} {p : X → J → X} {T : V →L[ℝ] V}

/-- All observed iterates are functions in a single pair of normed
spaces, even though the center of the plaque varies. -/
def observedPlaques (g : X → X) (e : X → W) (p : X → J → X)
    (i : ℕ × X) : J → W := e ∘ g^[i.1] ∘ p i.2

namespace ModelPlaque

variable (A : ModelPlaque g e p T)

theorem iterate_formula (n : ℕ) (x : X) {u : J} (hu : u ∈ ball (0 : J) 1) :
    g^[n] (p x u) = A.act (g^[n] x) ((T ^ n) (A.log x u)) := by
  induction n with
  | zero => simpa using (A.chart x u hu).symm
  | succ n ih =>
    rw [iterate_succ_apply', ih, A.covariance, iterate_succ_apply', pow_succ']
    rfl

/-- The factor involving the power of the model operator is retained
in the estimate for every pair, including the center and a plaque point. -/
theorem scaled_holder (hT : gelfandRadius T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ∀ u ∈ ball (0 : J) 1, ∀ w ∈ ball (0 : J) 1,
      ‖observedPlaques g e p (n, x) u - observedPlaques g e p (n, x) w‖ ≤
        C * ‖T ^ n‖ ^ A.θ * ‖u - w‖ ^ (A.θ * A.θ) := by
  obtain ⟨L, hl, hs⟩ := A.source
  obtain ⟨B, hb, hb'⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hT
  obtain ⟨H, hh, ht⟩ := A.target (B * L) (mul_pos hb hl)
  have hθ := A.pos
  have hd (n : ℕ) (x : X) (u : J) (hu : u ∈ ball (0 : J) 1) :
      ‖(T ^ n) (A.log x u)‖ ≤ B * L := by
    have h := hs x u hu 0 (mem_ball_self one_pos)
    rw [A.centered, sub_zero, sub_zero] at h
    apply (T ^ n).le_of_opNorm_le_of_le (by simpa using hb' n)
    exact h.trans (mul_le_of_le_one_right hl.le
      (Real.rpow_le_one (norm_nonneg u) (mem_ball_zero_iff.mp hu).le hθ.le))
  refine ⟨H * L ^ A.θ, by positivity, fun n x u hu w hw ↦ ?_⟩
  change ‖e (g^[n] (p x u)) - e (g^[n] (p x w))‖ ≤ _
  rw [A.iterate_formula n x hu, A.iterate_formula n x hw]
  refine (ht _ _ (hd n x u hu) _ (hd n x w hw)).trans ?_
  rw [← map_sub]
  have hbound := (T ^ n).le_of_opNorm_le_of_le le_rfl (hs x u hu w hw)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hbound hθ.le) hh).trans_eq ?_
  rw [Real.mul_rpow (norm_nonneg _) (by positivity),
    Real.mul_rpow hl.le (by positivity), Real.rpow_mul (norm_nonneg _)]
  ring

/-- All iterates have a common Hölder bound in the fixed coordinates. -/
theorem uniform_holder (hT : gelfandRadius T < 1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ i, ∀ u ∈ ball (0 : J) 1, ∀ w ∈ ball (0 : J) 1,
      ‖observedPlaques g e p i u - observedPlaques g e p i w‖ ≤
        H * ‖u - w‖ ^ (A.θ * A.θ) := by
  obtain ⟨B, hb, h⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hT
  obtain ⟨C, hc, hs⟩ := A.scaled_holder hT
  refine ⟨C * B ^ A.θ, by positivity, fun ⟨n, x⟩ u hu w hw ↦
    (hs n x u hu w hw).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (by simpa using h n) A.pos.le) hc)
    (by positivity)

theorem oscillation (hT : gelfandRadius T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ∀ u ∈ closedBall (0 : J) (1 / 2 : ℝ),
      ‖observedPlaques g e p (n, x) u - observedPlaques g e p (n, x) 0‖ ≤
        C * ‖T ^ n‖ ^ A.θ := by
  obtain ⟨C, hc, hs⟩ := A.scaled_holder hT
  refine ⟨C, hc, fun n x u hu ↦ ?_⟩
  have hu' : u ∈ ball (0 : J) 1 := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hu
  refine (hs n x u hu' 0 (mem_ball_self one_pos)).trans ?_
  rw [sub_zero]
  exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one
    (norm_nonneg _) (mem_ball_zero_iff.mp hu').le (mul_self_nonneg _))

end ModelPlaque

end SmoothDynamics.RankOne
