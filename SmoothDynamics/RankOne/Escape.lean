/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Expansivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Linarith

/-!
# Expansivity from a two-sided chord estimate

An orbit pair that stays close in both directions stays close after
any shift. If one of two fixed shifts doubles its observed distance,
the original distance is at most half of every uniform upper bound.
-/

@[expose] public section

open Function Filter Topology

namespace SmoothDynamics.RankOne

variable {M W : Type*} [MetricSpace M] [MetricSpace W]

private def OrbitClose (f : Equiv.Perm M) (ε : ℝ) (x y : M) : Prop :=
  (∀ n : ℕ, dist (f^[n] x) (f^[n] y) < ε) ∧
    ∀ n : ℕ, dist (f.symm^[n] x) (f.symm^[n] y) < ε

private theorem OrbitClose.step {f : Equiv.Perm M} {ε : ℝ} {x y : M}
    (h : OrbitClose f ε x y) : OrbitClose f ε (f x) (f y) := by
  refine ⟨fun n ↦ h.1 (n + 1), fun n ↦ ?_⟩
  cases n with
  | zero => exact h.1 1
  | succ n =>
    rw [iterate_succ_apply, iterate_succ_apply, f.symm_apply_apply, f.symm_apply_apply]
    exact h.2 n

private theorem OrbitClose.shift {f : Equiv.Perm M} {ε : ℝ} {x y : M}
    (h : OrbitClose f ε x y) (n : ℕ) : OrbitClose f ε (f^[n] x) (f^[n] y) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [iterate_succ_apply'] using ih.step

private theorem OrbitClose.reverse {f : Equiv.Perm M} {ε : ℝ} {x y : M}
    (h : OrbitClose f ε x y) : OrbitClose f.symm ε x y := ⟨h.2, h.1⟩

/-- Either a fixed forward shift or a fixed backward shift doubles
the observed distance of each sufficiently close pair. -/
theorem expansive_of_chord_doubling {f : Equiv.Perm M} {e : M → W}
    (he : UniformContinuous e) (hi : Injective e) (n m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x y, dist x y < δ → 2 * dist (e x) (e y) ≤
      max (dist (e (f^[n] x)) (e (f^[n] y)))
        (dist (e (f.symm^[m] x)) (e (f.symm^[m] y)))) :
    ∃ ε, ExpansiveAt f ε := by
  obtain ⟨r, hr, hb⟩ := Metric.uniformContinuous_iff.mp he 1 one_pos
  have hu (k : ℕ) : ∀ x y, OrbitClose f (min δ r) x y →
      dist (e x) (e y) ≤ (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero =>
      intro x y hxy
      rw [pow_zero]
      exact (hb ((lt_min_iff.mp (hxy.1 0)).2 : dist x y < r)).le
    | succ k ih =>
      intro x y hxy
      have hh := (h x y (lt_min_iff.mp (hxy.1 0)).1).trans (max_le
        (ih _ _ (hxy.shift n)) (ih _ _ (hxy.reverse.shift m).reverse))
      rw [pow_succ]
      linarith only [hh]
  refine ⟨min δ r, lt_min hδ hr, fun x y hf hg ↦ hi (dist_le_zero.mp ?_)⟩
  exact ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      (Eventually.of_forall fun k ↦ hu k x y ⟨hf, hg⟩)

end SmoothDynamics.RankOne
