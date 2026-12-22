/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.EntropyDimension
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring

/-!
# Exponential growth of cumulative sums

If a nonnegative sequence has positive logarithmic growth rate, summing
along a finite orbit segment up to time n preserves that rate. No uniform
bound on the ratio of successive terms is needed.
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace SmoothDynamics.GrowthTransport

variable {u v : ℕ → ℝ} {a b : ℝ}

/-- Exponential sequences with real rates. -/
theorem hasRate_exp (a : ℝ) : HasRate (fun n : ℕ => exp (a * n)) a := by
  refine ⟨.of_forall fun _ => exp_pos _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [log_exp, ← div_eq_inv_mul, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']

/-- Exponential rates subtract on quotients. -/
theorem HasRate.div (hu : HasRate u a) (hv : HasRate v b) :
    HasRate (fun n => u n / v n) (a - b) := by
  refine ⟨(hu.1.and hv.1).mono fun _ hn => div_pos hn.1 hn.2, (hu.2.sub hv.2).congr' ?_⟩
  filter_upwards [hu.1, hv.1] with n hn hn'
  rw [log_div hn.ne' hn'.ne', mul_sub]

/-- Eventual upper exponential envelope. -/
theorem HasRate.eventually_le_exp (hu : HasRate u a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, u n ≤ exp (b * n) := by
  filter_upwards [hu.1, hu.tendsto_log_div.eventually_lt_const hab, eventually_gt_atTop 0]
    with n hp hn hn'
  exact (log_le_iff_le_exp hp).mp ((div_lt_iff₀ (Nat.cast_pos.mpr hn')).mp hn).le

/-- Eventual lower exponential envelope. -/
theorem HasRate.eventually_exp_le (hu : HasRate u a) (hab : b < a) :
    ∀ᶠ n : ℕ in atTop, exp (b * n) ≤ u n := by
  filter_upwards [hu.1, hu.tendsto_log_div.eventually_const_lt hab, eventually_gt_atTop 0]
    with n hp hn hn'
  exact (le_log_iff_exp_le hp).mp ((lt_div_iff₀ (Nat.cast_pos.mpr hn')).mp hn).le

/-- One constant controls all times at every strictly larger rate. -/
theorem HasRate.exp_bound (hu : HasRate u a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, u n ≤ C * exp (b * n) := by
  obtain ⟨C, hC⟩ := ((hu.div (hasRate_exp b)).tendsto_zero (sub_neg.mpr hab)).bddAbove_range
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun n => ?_⟩
  exact (div_le_iff₀ (exp_pos _)).mp ((hC (mem_range_self n)).trans (le_max_left _ _))

/-- Positive exponential growth is unchanged by summing all preceding terms
including the last. -/
theorem HasRate.partial_sum (hu : HasRate u a) (ha : 0 < a) (hn : ∀ n, 0 ≤ u n) :
    HasRate (fun n => ∑ i ∈ Finset.range (n + 1), u i) a := by
  let S (n : ℕ) := ∑ i ∈ Finset.range (n + 1), u i
  have hlow (n : ℕ) : u n ≤ S n :=
    Finset.single_le_sum (f := u) (fun i _ => hn i) (Finset.self_mem_range_succ n)
  have hp : ∀ᶠ n in atTop, 0 < S n := hu.1.mono fun n hn' => hn'.trans_le (hlow n)
  refine ⟨hp, tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
  · filter_upwards [hu.2.eventually_const_lt hb, hu.1] with n h h'
    exact h.trans_le (mul_le_mul_of_nonneg_left (log_le_log h' (hlow n)) (by positivity))
  · obtain ⟨d, hd, hdb⟩ := exists_between hb
    obtain ⟨C, hc, hC⟩ := hu.exp_bound hd
    have hd' := one_lt_exp_iff.mpr (ha.trans hd)
    let K := C * exp d / (exp d - 1)
    have hK : 0 < K := div_pos (mul_pos hc (exp_pos _)) (sub_pos.mpr hd')
    have hsum (n : ℕ) : S n ≤ K * exp (d * n) := by
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), C * exp d ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa only [mul_comm d (i : ℝ), exp_nat_mul] using hC i
        _ = C * ((exp d ^ (n + 1) - 1) / (exp d - 1)) := by
          rw [← Finset.mul_sum, geom_sum_eq hd'.ne']
        _ ≤ C * (exp d ^ (n + 1) / (exp d - 1)) := by
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (sub_le_self _ zero_le_one) (sub_nonneg.mpr hd'.le)) hc.le
        _ = _ := by
          unfold K
          rw [mul_comm d (n : ℝ), exp_nat_mul, pow_succ]
          ring
    have h := (hasRate_const hK).mul (hasRate_exp d)
    rw [zero_add] at h
    filter_upwards [h.2.eventually_lt_const hdb, hp] with n h' hn'
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (log_le_log hn' (hsum n)) (by positivity)) h'

end SmoothDynamics.GrowthTransport
