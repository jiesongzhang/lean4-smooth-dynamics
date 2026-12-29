import TheoremBBridge.ArcLog

/-!
# Logarithmic oscillation exponents under rescaling of the radius

A two-sided comparison with two fixed multiples of the radius preserves a
positive exponent. Positivity for small radii follows even if a function
initially takes the value zero.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung.Vertical

variable {u v : ℝ → ℝ} {a b κ : ℝ}

private theorem log_radius_scale (ha : 0 < a)
    (h : Tendsto (fun r => Real.log (u r) / Real.log r) (𝓝[>] 0) (𝓝 κ)) :
    Tendsto (fun r => Real.log (u (a*r)) / Real.log r) (𝓝[>] 0) (𝓝 κ) := by
  have hscale : Tendsto (fun r => a*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul a
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos ha hr
  have hlog : Tendsto (fun r => Real.log (a*r) / Real.log r) (𝓝[>] 0) (𝓝 1) := by
    have hh := (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log a)).add_const 1
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    rw [Real.log_mul ha.ne' hr.1.ne',add_div,div_self (Real.log_neg hr.1 hr.2).ne]
  have hmul := (h.comp hscale).mul hlog
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [hscale.eventually (Ioo_mem_nhdsGT zero_lt_one)] with r hr
  exact div_mul_div_cancel₀ (Real.log_neg hr.1 hr.2).ne

/-- Change the radius of the bounding oscillations before taking logarithms. -/
theorem log_radius_squeeze (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ)
    (h : Tendsto (fun r => Real.log (u r) / Real.log r) (𝓝[>] 0) (𝓝 κ))
    (hbound : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ u (a*r) ∧ u (a*r) ≤ v r ∧ v r ≤ u (b*r)) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < v r) ∧
      Tendsto (fun r => Real.log (v r) / Real.log r) (𝓝[>] 0) (𝓝 κ) := by
  have hlo := log_radius_scale ha h
  have hhi := log_radius_scale hb h
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < u (a*r) := by
    filter_upwards [hlo.eventually_const_lt hκ,hbound] with r hr hb'
    refine hb'.1.lt_of_ne fun he => ?_
    rw [← he, Real.log_zero, zero_div] at hr
    exact lt_irrefl _ hr
  refine ⟨?_,tendsto_of_tendsto_of_tendsto_of_le_of_le' hhi hlo ?_ ?_⟩
  · filter_upwards [hp,hbound] with r hr hh using hr.trans_le hh.2.1
  · filter_upwards [hp,hbound,Ioo_mem_nhdsGT zero_lt_one] with r hr hh h1
    exact div_le_div_of_nonpos_of_le (Real.log_neg h1.1 h1.2).le
      (Real.log_le_log (hr.trans_le hh.2.1) hh.2.2)
  filter_upwards [hp,hbound,Ioo_mem_nhdsGT zero_lt_one] with r hr hh h1
  exact div_le_div_of_nonpos_of_le (Real.log_neg h1.1 h1.2).le (Real.log_le_log hr hh.2.1)

end LedrappierYoung.Vertical
