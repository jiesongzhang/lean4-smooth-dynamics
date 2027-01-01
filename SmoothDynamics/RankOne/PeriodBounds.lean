/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HigherAbsorption
public import SmoothDynamics.RankOne.JetTaylor
public import SmoothDynamics.RankOne.DensePlaques
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Choose

/-!
# A priori bounds over periodic centers

A map smooth on an open ball may have unbounded derivatives there. The
contraction equation moves the middle map to a smaller closed ball and
thereby supplies individual bounds on the original open ball. A finite
orbit gives subexponential growth. Absorption then removes the dependence
on the period.
-/

@[expose] public section

open Function Set Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

universe u

variable {I X : Type*} {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace E]
    {M q θ H : ℝ} {L : ℕ → ℝ}

namespace ContractingFamily

variable {σ : I → I} {v : I → E → F} {b : I → F → F} {c : I → E → E}
    (S : ContractingFamily σ v b c M q θ H L)

include S

/-- At a fixed index, obtain a bound on the full open ball. -/
theorem individual_bound (r : ℕ) (hr : 0 < r) (i : I) :
    ∃ C : ℝ, ∀ x ∈ ball 0 1, ‖iteratedFDeriv ℝ r (v i) x‖ ≤ C := by
  have hi : closedBall (0 : E) q ⊆ ball 0 1 := closedBall_subset_ball S.q_lt_one
  obtain ⟨K, _, hK⟩ := compact_derivative_bounds (g := v (σ i))
    (isCompact_closedBall (0 : E) q) (fun y hy ↦ S.smooth (σ i) y (hi hy))
  let D : ℕ → ℝ := fun _ ↦ L r
  refine ⟨compositionEstimate (compositionEstimate D K) D r, fun x hx ↦ ?_⟩
  have hdiff : ∀ z ∈ ball (0 : E) 1, DifferentiableAt ℝ (c i) z :=
    fun z hz ↦ (S.source_smooth i z hz).differentiableAt (by simp)
  have hh := (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
    hdiff (S.source_first i) (mem_ball_self zero_lt_one) hx
  rw [S.fixes i, sub_zero, sub_zero] at hh
  have hq : c i x ∈ closedBall 0 q := by
    rw [mem_closedBall, dist_zero_right]
    rw [mem_ball, dist_zero_right] at hx
    exact hh.trans (mul_le_of_le_one_right S.q_pos.le hx.le)
  have hv := S.smooth (σ i) (c i x) (hi hq)
  have hb := S.target_smooth i x hx
  rw [S.derivative_equation i hx r]
  refine composition_estimate (f := c i) (g := b i ∘ v (σ i)) (x := x)
    (A := compositionEstimate D K) (B := D) hr (S.source_smooth i x hx)
    (hb.comp (c i x) hv) ?_ (S.source_bounds i x hx r)
  intro k hk hkr
  exact composition_estimate (f := v (σ i)) (g := b i) (x := c i x) (A := D) (B := K)
    hk hv hb (fun t ht htk ↦ S.target_bounds i x hx r t ht (htk.trans hkr))
    (fun t _ _ ↦ hK t (c i x) hq)

/-- There is no need for a uniform upper bound on the periods. -/
theorem periodic_growth (hper : ∀ i, ∃ p : ℕ, 0 < p ∧ σ^[p] i = i)
    (r : ℕ) (hr : 0 < r) : DerivativeGrowth σ v r := by
  intro i ε hε
  obtain ⟨p, hp, hi⟩ := hper i
  have hpt : IsPeriodicPt σ p i := hi
  choose B hB using S.individual_bound r hr
  let a (n : ℕ) := |B (σ^[n] i)|
  let C := ∑ n ∈ Finset.range p, a n
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C, fun n x hx ↦ ?_⟩
  have hle : a (n % p) ≤ C := Finset.single_le_sum
    (f := a) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.mod_lt n hp))
  dsimp only [a] at hle
  rw [hpt.iterate_mod_apply n] at hle
  have hexp : 1 ≤ Real.exp (ε * n) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hε.le (Nat.cast_nonneg n))
  calc
    _ ≤ B (σ^[n] i) := hB (σ^[n] i) x hx
    _ ≤ |B (σ^[n] i)| := le_abs_self _
    _ ≤ C := hle
    _ ≤ _ := le_mul_of_one_le_right hC hexp

end ContractingFamily

variable [MetricSpace X] {d : Set X} {σ : d → d} {v : X → E → F}
    {b : d → F → F} {c : d → E → E}

/-- From a contraction equation on periodic centers to a uniform
smooth family on all centers, with no assumed derivative growth. -/
theorem dense_of_periodic_equation (hd : Dense d)
    (hc : ∀ i x, x ∈ ball (0 : E) 1 → ContinuousAt (uncurry v) (i, x))
    (S : ContractingFamily σ (fun i ↦ v i.val) b c M q θ H L)
    (hp : ∀ i, ∃ p : ℕ, 0 < p ∧ σ^[p] i = i) :
    ∃ C : ℕ → ℝ, DensePlaques v d (ball 0 1) C := by
  have hb (j : ℕ) : ∃ B : ℝ, 0 < j → ∀ i : d, ∀ x ∈ ball (0 : E) 1,
      ‖iteratedFDeriv ℝ j (v i.val) x‖ ≤ B := by
    by_cases hj : 0 < j
    · obtain ⟨B, hB⟩ := S.uniform_positive_derivatives (S.periodic_growth hp) j hj
      exact ⟨B, fun _ ↦ hB⟩
    · exact ⟨0, fun h ↦ (hj h).elim⟩
  choose C hC using hb
  exact ⟨C, DensePlaques.of_continuousAt (H := v) (C := C) hd isOpen_ball hc
    (fun i hi ↦ S.smooth ⟨i, hi⟩) (fun j hj i hi ↦ hC j hj ⟨i, hi⟩)⟩

end SmoothDynamics.RankOne
