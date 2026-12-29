import TheoremBBridge.BallComparison

/-!
# Almost sure small-scale dilation of balls

The exponent loss is arbitrarily small. The two constant multipliers
may be chosen after the center, since rational upper and lower bounds
are enough.
-/

open MeasureTheory Filter Metric Set
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.EntropyDimension LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {m : ℕ} {f : X → Fin m → ℝ} {K J : ℝ≥0} {ε : ℝ}

private theorem fixed_dilation (hl : LipschitzWith K f) (hj : AntilipschitzWith J f)
    (hε : 0 < ε) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ.real (ball x (c*r)) * r ^ ε ≤ μ.real (ball x (d*r)) := by
  classical
  rcases le_or_gt c 0 with hc | hc
  · refine .of_forall fun x => ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp [ball_eq_empty.mpr (mul_nonpos_of_nonpos_of_nonneg hc hr.le), measureReal_nonneg]
  let s := scale (-1)
  have hs (n : ℕ) : 0 < s n := scale_pos _ _
  let t (n : ℕ) := d * s (n+1)
  obtain ⟨C,hC,hball⟩ := ae_ball_comparison (μ := μ) hl hj
    (b := c * Real.exp 1 / d) (r := t) (fun n => mul_pos hd (hs _))
  have heq (n : ℕ) : c * Real.exp 1 / d * t n = c * s n := by
    rw [show t n = d * s (n+1) from rfl, ← mul_assoc, div_mul_cancel₀ _ hd.ne',
      mul_assoc, show s = scale (-1) from rfl, scale, scale, ← Real.exp_add, Nat.cast_succ]
    congr 2
    ring
  have hrate := ((hasRate_const hC).mul loss_rate).mul (scale_rate (-ε))
  have hcost := rate_le_scale hrate (show 0 + 0 + -ε < 0 by linarith)
  have he (n : ℕ) : s n ^ ε = scale (-ε) n := by
    rw [Real.rpow_def_of_pos (hs n), show s = scale (-1) from rfl,
      scale, scale, Real.log_exp]
    congr 1
    ring
  have hl : Tendsto s atTop (𝓝 0) :=
    (scale_rate (-1)).tendsto_zero (by norm_num)
  filter_upwards [hball] with x hx
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hx.and hcost)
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
  obtain ⟨hm,hb⟩ := hk n hkn
  rw [heq] at hm
  have hmul : C * loss n * (s n ^ ε) ≤ 1 := by
    rw [he]
    exact hb.trans_eq (by simp [scale])
  have h₁ : μ.real (ball x (c*r)) ≤ μ.real (ball x (c*s n)) :=
    measureReal_mono (ball_subset_ball (by gcongr))
  have h₂ : μ.real (ball x (t n)) ≤ μ.real (ball x (d*r)) :=
    measureReal_mono (ball_subset_ball (mul_le_mul_of_nonneg_left hf.2 hd.le))
  apply (mul_le_mul (h₁.trans hm) (Real.rpow_le_rpow hr.1.le hh.le hε.le)
    (Real.rpow_nonneg hr.1.le _) (measureReal_nonneg.trans hm)).trans
  rw [mul_right_comm]
  exact (mul_le_of_le_one_left measureReal_nonneg hmul).trans h₂


/-- The multipliers may depend on the center, and no uniform doubling
bound is needed for the probability. -/
theorem ae_dilation (hl : LipschitzWith K f) (hj : AntilipschitzWith J f)
    (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ c : ℝ, ∀ d > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ.real (ball x (c*r)) * r ^ ε ≤ μ.real (ball x (d*r)) := by
  have he (c d : ℚ) : ∀ᵐ x ∂μ, 0 < (d : ℝ) → ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ.real (ball x (c*r)) * r ^ ε ≤ μ.real (ball x (d*r)) := by
    by_cases hd : 0 < (d : ℝ)
    · exact (fixed_dilation hl hj hε c hd).mono fun _ h _ => h
    exact .of_forall fun _ h => (hd h).elim
  filter_upwards [ae_all_iff.mpr fun c => ae_all_iff.mpr (he c)] with x hx c d hd
  obtain ⟨u,hu,_⟩ := exists_rat_btwn (lt_add_one c)
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hd
  filter_upwards [hx u v hv, self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  exact (mul_le_mul_of_nonneg_right (measureReal_mono (ball_subset_ball
    (mul_le_mul_of_nonneg_right hu.le hr'.le))) (Real.rpow_nonneg hr'.le ε)).trans
    (hr.trans (measureReal_mono (ball_subset_ball (mul_le_mul_of_nonneg_right hv'.le hr'.le))))

end InvariantGraphs.TwoSided.Counting
