import TheoremBBridge.RelativeLocalOverlap

/-!
# Interpolating an upper estimate

Select the last sampled radius strictly above the requested radius.
The exponent slack absorbs the ratio between two neighbouring radii
for either sign of the exponent.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ Y} {π : Y → X} {K χ d e : ℝ} {L : ℝ≥0} {S : Set Y}
    {D E : Label X} {p q : Block Y} {P Q C : ℕ → Block Y}


private theorem upper_scaled_rpow {c : ℝ} (hc : 0 < c) (χ e : ℝ) (n : ℕ) :
    (c * scale (-χ) n) ^ e = c ^ e * scale (e * -χ) n := by
  rw [Real.mul_rpow hc.le (scale_pos _ _).le, Real.rpow_def_of_pos (scale_pos _ _),
    scale,Real.log_exp,scale]
  congr 2
  ring


omit [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] in
theorem relative_upper_radii {x : X} {y : Y} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hχ : 0 < χ) (he : e < d)
    (h : ∀ᶠ n in atTop, ν.real (ball y (c * scale (-χ) n)) ≤
      μ.real (ball x (t * scale (-χ) n)) * scale (d * -χ) n) :
    ∃ K > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ν.real (ball y r) ≤ μ.real (ball x (K*r)) * r ^ e := by
  classical
  let C := c * Real.exp (-χ)
  have hC : 0 < C := mul_pos hc (Real.exp_pos _)
  let B := min (c ^ e) (C ^ e)
  have hB : 0 < B := lt_min (Real.rpow_pos_of_pos hc e) (Real.rpow_pos_of_pos hC e)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.and
    (eventually_mul_scale_lt (inv_pos.mpr hB) (mul_lt_mul_of_neg_right he (neg_lt_zero.mpr hχ))))
  refine ⟨t/C,div_pos ht hC,?_⟩
  let s (n : ℕ) := c * scale (-χ) n
  have hs (n : ℕ) : 0 < s n := mul_pos hc (scale_pos _ _)
  have hl : Tendsto s atTop (𝓝 0) := by
    simpa only [s,mul_zero] using ((scale_rate (-χ)).tendsto_zero
      (neg_lt_zero.mpr hχ)).const_mul c
  filter_upwards [Ioo_mem_nhdsGT (lt_min (hs k) zero_lt_one)] with r hr
  have h : ∃ n : ℕ, k < n ∧ s n ≤ r :=
    ((eventually_gt_atTop k).and (hl.eventually_le_const hr.1)).exists
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find h ≠ 0 by have := (Nat.find_spec h).1; omega)
  have hf := Nat.find_spec h
  rw [hn] at hf
  have hkn : k ≤ n := Nat.le_of_lt_succ hf.1
  have hh : r < s n := by
    rcases hkn.eq_or_lt with rfl | hlt
    · exact (lt_min_iff.mp hr.2).1
    exact lt_of_not_ge fun hle => Nat.find_min h (show n < Nat.find h by omega) ⟨hlt, hle⟩

  have heq : s (n+1) = C * scale (-χ) n := by
    unfold s C
    rw [mul_assoc,scale,scale,←Real.exp_add,Nat.cast_succ]
    congr 2
    ring
  rw [heq] at hf
  have hrx : t * scale (-χ) n ≤ t/C * r := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hC).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hf.2 ht.le])
  have hre : B * scale (e * -χ) n ≤ r ^ e := by
    rcases le_total 0 e with he' | he'
    · refine le_trans ?_ (Real.rpow_le_rpow (mul_pos hC (scale_pos _ _)).le hf.2 he')
      rw [upper_scaled_rpow hC]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (scale_pos _ _).le
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hr.1 hh.le he')
    unfold s
    rw [upper_scaled_rpow hc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (scale_pos _ _).le
  obtain ⟨h₁,h₂⟩ := hk n hkn
  rw [inv_mul_lt_iff₀ hB] at h₂
  refine (measureReal_mono (ball_subset_ball hh.le)).trans (h₁.trans ?_)
  exact mul_le_mul (measureReal_mono (ball_subset_ball hrx)) (h₂.le.trans hre)
    (scale_pos _ _).le measureReal_nonneg

end InvariantGraphs.TwoSided.Counting
