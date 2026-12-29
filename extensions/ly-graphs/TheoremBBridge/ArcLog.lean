import TheoremDPerturbation

/-! A multiplicative comparison of nonnegative oscillations preserves
the logarithmic exponent, even when both oscillations vanish. -/

open Filter
open scoped Topology

namespace LedrappierYoung.Vertical

theorem log_comparable {u v : ℝ → ℝ} {a K : ℝ} (hK : 1 ≤ K)
    (hu : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ u r ∧ u r ≤ v r ∧ v r ≤ K * u r)
    (h : Tendsto (fun r => Real.log (u r) / Real.log r) (𝓝[>] (0:ℝ)) (𝓝 a)) :
    Tendsto (fun r => Real.log (v r) / Real.log r) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  apply h.congr_dist
  have hb := (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log K)).abs
  rw [abs_zero] at hb
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hb
  filter_upwards [hu] with r hr
  obtain ⟨hn,hl,ht⟩ := hr
  rw [Real.dist_eq,← sub_div,abs_div,abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  rcases hn.eq_or_lt with hz | hp
  · have hv : v r = 0 := by rw [← hz,mul_zero] at ht; exact ht.antisymm (hn.trans hl)
    rw [← hz,hv,sub_self,abs_zero]
    exact abs_nonneg _
  have hs := Real.log_le_log hp hl
  have he := Real.log_le_log (hp.trans_le hl) ht
  rw [Real.log_mul (zero_lt_one.trans_le hK).ne' hp.ne'] at he
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hs)]
  exact (sub_le_iff_le_add.mpr he).trans (le_abs_self _)

end LedrappierYoung.Vertical
