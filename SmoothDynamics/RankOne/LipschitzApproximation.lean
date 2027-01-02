/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiability via local Lipschitz approximations

The derivative at a point can be recovered from approximations whose
errors have vanishing Lipschitz constants on neighborhoods of the
point. The neighborhoods may shrink arbitrarily quickly.
-/

@[expose] public section

open Filter Asymptotics Metric
open scoped Topology

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {f : E → F}
    {g : ℕ → E → F} {C : ℕ → ℝ}

private theorem cauchy_approximate_derivative
    (hd : ∀ n, DifferentiableAt ℝ (g n) x) (hc : ∀ n, 0 ≤ C n)
    (h₀ : Tendsto C atTop (𝓝 0))
    (he : ∀ n, ∀ᶠ y in 𝓝 x,
      ‖(f y - g n y) - (f x - g n x)‖ ≤ C n * ‖y - x‖) :
    CauchySeq (fun n ↦ fderiv ℝ (g n) x) := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₀.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (show C n + C m < ε by linarith [hN n hn, hN m hm])
  apply ((hd n).hasFDerivAt.sub (hd m).hasFDerivAt).le_of_lip' (add_nonneg (hc n) (hc m))
  filter_upwards [he n, he m] with y hy hz
  change ‖(g n y - g m y) - (g n x - g m x)‖ ≤ _
  rw [show (g n y - g m y) - (g n x - g m x) =
      ((f y - g m y) - (f x - g m x)) - ((f y - g n y) - (f x - g n x)) by abel,
    add_comm (C n), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hz hy)

/-- A differentiable approximating sequence with vanishing local
Lipschitz errors makes its limit differentiable. The error is tested
only against increments from the base point. -/
theorem differentiableAt_of_lipschitz_errors [CompleteSpace F]
    (hd : ∀ n, DifferentiableAt ℝ (g n) x) (hc : ∀ n, 0 ≤ C n)
    (h₀ : Tendsto C atTop (𝓝 0))
    (he : ∀ n, ∀ᶠ y in 𝓝 x,
      ‖(f y - g n y) - (f x - g n x)‖ ≤ C n * ‖y - x‖) :
    DifferentiableAt ℝ f x := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchy_approximate_derivative hd hc h₀ he)
  refine ⟨L, hasFDerivAt_iff_isLittleO.mpr (isLittleO_iff.mpr ?_)⟩
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hLn⟩ :=
    ((h₀.eventually (gt_mem_nhds hε')).and (hL.eventually (ball_mem_nhds L hε'))).exists
  have hn' : ‖fderiv ℝ (g n) x - L‖ ≤ ε / 3 := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hLn).le
  filter_upwards [he n, isLittleO_iff.mp (hd n).hasFDerivAt.isLittleO hε'] with y hy hy'
  let D := fderiv ℝ (g n) x
  have hm : ‖(D - L) (y - x)‖ ≤ ε / 3 * ‖y - x‖ :=
    ((D - L).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn' (norm_nonneg _))
  have he' : ‖(f y - g n y) - (f x - g n x)‖ ≤ ε / 3 * ‖y - x‖ :=
    hy.trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
  change ‖f y - f x - L (y - x)‖ ≤ ε * ‖y - x‖
  calc
    _ = ‖((f y - g n y) - (f x - g n x)) +
          (g n y - g n x - D (y - x)) + (D - L) (y - x)‖ := by
      rw [sub_apply]
      congr 1
      abel
    _ ≤ (ε / 3 * ‖y - x‖ + ε / 3 * ‖y - x‖) + ε / 3 * ‖y - x‖ :=
      (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add he' hy')) hm)
    _ = _ := by ring

end SmoothDynamics.RankOne
