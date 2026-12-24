module

public import ErgodicTheory.Ergodic.Birkhoff
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp

/-!
# Ergodic information accumulated between two exponential scales

At target radius `exp (-c*n)`, the rate `s > c` reaches this scale by time
`⌈c/s*n⌉`. The remaining segment of the orbit contributes a fraction
`1-c/s` of the asymptotic information per iterate, giving the coefficient
`1/c - 1/s` when normalized by the logarithmic radius.
-/

@[expose] public section

open Filter MeasureTheory Finset
open scoped Topology

namespace InvariantGraphs

/-- First integer time at which contraction at rate `s` reaches the scale
corresponding to `n` iterates at rate `c`, for `0 < c < s`. -/
noncomputable def windowStart (c s : ℝ) (n : ℕ) : ℕ := ⌈c / s * (n : ℝ)⌉₊

variable {c s : ℝ}

theorem windowStart_le (hc : 0 < c) (hcs : c < s) (n : ℕ) :
    windowStart c s n ≤ n := by
  apply Nat.ceil_le.mpr
  exact mul_le_of_le_one_left (Nat.cast_nonneg n) ((div_lt_one (hc.trans hcs)).mpr hcs).le

theorem tendsto_windowStart (hc : 0 < c) (hcs : c < s) :
    Tendsto (windowStart c s) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hc (hc.trans hcs)))

theorem exp_windowStart_le (hc : 0 < c) (hcs : c < s) (n : ℕ) :
    Real.exp (-s * (windowStart c s n : ℝ)) ≤ Real.exp (-c * (n : ℝ)) := by
  rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
  have hs := hc.trans hcs
  have h : c / s * (n : ℝ) ≤ (windowStart c s n : ℝ) := Nat.le_ceil _
  rw [div_mul_eq_mul_div, div_le_iff₀ hs, mul_comm _ s] at h
  exact h

/-- The rounding error in the window length is sublinear. -/
theorem tendsto_windowStart_div (hc : 0 < c) (hcs : c < s) :
    Tendsto (fun n : ℕ => (windowStart c s n : ℝ) / n) atTop (𝓝 (c / s)) := by
  have hu : Tendsto (fun n : ℕ => c / s + 1 / n) atTop (𝓝 (c / s)) := by
    simpa using (tendsto_const_nhds (x := c / s)).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (Nat.le_ceil _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    exact (Nat.ceil_lt_add_one
      (mul_nonneg (div_pos hc (hc.trans hcs)).le hn'.le)).le

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → X} {W : X → ℝ} {Δ : ℝ}

/-- Birkhoff on the whole orbit segment and on its shorter prefix. The
normalization here is by the full length, not by the number of terms. -/
theorem ae_sum_window (he : Ergodic f μ) (hint : Integrable W μ)
    (hc : 0 < c) (hcs : c < s) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ =>
      (∑ j ∈ Ico (windowStart c s n) n, W (f^[j] x)) / (n : ℝ)) atTop
        (𝓝 ((1 - c / s) * ∫ x, W x ∂μ)) := by
  have hm := tendsto_windowStart hc hcs
  filter_upwards [ErgodicTheory.tendsto_birkhoffAverage_ae_integral he hint] with x hx
  rw [sub_mul, one_mul]
  refine (hx.sub ((tendsto_windowStart_div hc hcs).mul (hx.comp hm))).congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  have hn' : (windowStart c s n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [sum_Ico_eq_sub (fun j => W (f^[j] x)) (windowStart_le hc hcs n)]
  simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_mul_inv]
  rw [mul_assoc (windowStart c s n : ℝ), mul_left_comm _ (windowStart c s n : ℝ)⁻¹,
    ← mul_assoc (windowStart c s n : ℝ), mul_inv_cancel₀ hn']
  ring

/-- Every strict exponent below the information gain works on one common
full-measure set. No independence of the successive observations is needed. -/
theorem ae_exp_window (he : Ergodic f μ) (hint : Integrable W μ)
    (hmean : Δ ≤ ∫ x, W x ∂μ) (hc : 0 < c) (hcs : c < s) :
    ∀ᵐ x ∂μ, ∀ q : ℝ, q < (1 / c - 1 / s) * Δ → ∀ᶠ n : ℕ in atTop,
      Real.exp (q * c * n) ≤ ∏ j ∈ Ico (windowStart c s n) n, Real.exp (W (f^[j] x)) := by
  filter_upwards [ae_sum_window he hint hc hcs] with x hx
  intro q hq
  have hbound : q * c < (1 - c / s) * ∫ x, W x ∂μ := by
    calc
      q * c < (1 / c - 1 / s) * Δ * c := mul_lt_mul_of_pos_right hq hc
      _ = (1 - c / s) * Δ := by
        have hs := hc.trans hcs
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmean
        (sub_nonneg.mpr ((div_lt_one (hc.trans hcs)).mpr hcs).le)
  filter_upwards [hx.eventually (lt_mem_nhds hbound), eventually_gt_atTop (0 : ℕ)] with n hn hn'
  rw [← Real.exp_sum, Real.exp_le_exp]
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr hn')).mp hn).le

end InvariantGraphs
