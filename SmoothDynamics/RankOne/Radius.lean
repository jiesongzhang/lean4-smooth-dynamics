/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Growth
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Growth estimates after spectral truncation

The Gelfand radius of a real endomorphism is defined by the norm growth
of its powers. This avoids any assumption about splitting over the reals.
The operator in the inverse bound is the restriction to the retained
space of jets.
-/

@[expose] public section

open Filter Function
open scoped Topology

namespace SmoothDynamics.RankOne

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Apply an operator power by iterating its underlying function. -/
theorem clm_pow_iterate (T : V ≃L[ℝ] V) (n : ℕ) (v : V) :
    (T.toContinuousLinearMap ^ n) v = (T : V → V)^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, iterate_succ_apply]
    exact ih (T v)

/-- The power as a linear equivalence and the operator power agree. -/
theorem clm_pow_equiv (T : V ≃L[ℝ] V) (n : ℕ) :
    (T ^ n).toContinuousLinearMap = T.toContinuousLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ContinuousLinearEquiv.toContinuousLinearMap_mul, ih, pow_succ]

/-- A strict spectral bound below one gives decay of the forward powers. -/
theorem jet_power_decay {T : V ≃L[ℝ] V}
    (h : gelfandRadius T.toContinuousLinearMap < 1) :
    Tendsto (fun n : ℕ ↦ ‖(T ^ n).toContinuousLinearMap‖) atTop (𝓝 0) := by
  obtain ⟨r, h₁, h₂⟩ := exists_between h
  have hr := (gelfandRadius_nonneg T.toContinuousLinearMap).trans h₁.le
  obtain ⟨C, _, hc⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T.toContinuousLinearMap h₁
  have ht : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr h₂).const_mul C
  refine squeeze_zero (fun n ↦ norm_nonneg (T ^ n).toContinuousLinearMap) (fun n ↦ ?_) ht
  rw [clm_pow_equiv]
  exact hc n

/-- Choose a single inverse growth rate compatible with the Taylor
remainder. All constants can depend on the return. -/
theorem jet_inverse_gap {T : V ≃L[ℝ] V} {r : ℝ} (hr : 0 < r)
    (h : gelfandRadius T.symm.toContinuousLinearMap * r < 1) :
    ∃ C s : ℝ, 0 ≤ C ∧ 0 ≤ s ∧ s * r < 1 ∧
      ∀ n : ℕ, ∀ v : V, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖ := by
  obtain ⟨s, hs, hsr⟩ := exists_between ((lt_div_iff₀ hr).mpr h)
  obtain ⟨C, hC, hc⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T.symm.toContinuousLinearMap hs
  refine ⟨C, s, hC.le, (gelfandRadius_nonneg T.symm.toContinuousLinearMap).trans hs.le,
    (lt_div_iff₀ hr).mp hsr, fun n v ↦ ?_⟩
  rw [← clm_pow_iterate T.symm n v]
  exact (T.symm.toContinuousLinearMap ^ n).le_of_opNorm_le (hc n) v

end SmoothDynamics.RankOne
