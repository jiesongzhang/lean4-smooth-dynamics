module

public import PesinBridge.DOscillationRate
import Mathlib.Tactic.Linarith

/-!
# Oscillation from upper and lower estimates on return windows

We use the real-time multiplicative windows of
`SmoothDynamicsErgodic.ReturnWindow`. The threshold radius and the
comparison value can both vary subexponentially relative to their
asymptotic rates. An estimate on all radii on the appropriate side of
the threshold suffices, with no regularity assumed of the oscillation.
-/

@[expose] public section

open Filter Topology Real SmoothDynamicsErgodic.ReturnWindow

namespace InvariantGraphs.DOscillation

variable {R W : ℕ → ℝ} {a b u v θ : ℝ} {Q : ℕ → Prop} {ω : ℝ → ℝ}

/-- For times above the lower endpoint, a decaying sequence lies
strictly below any larger exponential comparison function. -/
theorem Rate.after (h : Rate W (-b)) (hb : 0 < b) (hu : θ < u * b) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t → u * t < n → W n < exp (-θ * t) := by
  filter_upwards [h.limit.eventually_lt_const (neg_neg_of_pos hb),
    (h.limit.const_mul u).eventually_lt_const (show u * -b < -θ by linarith),
    eventually_gt_atTop 0] with n hn hθ hn' t ht hut
  rw [← log_lt_iff_lt_exp (h.pos n)]
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn').ne'
  calc
    _ = (n : ℝ) * (log (W n) / n) := (mul_div_cancel₀ _ hne).symm
    _ < u * t * (log (W n) / n) := mul_lt_mul_of_neg_right hut hn
    _ = u * (log (W n) / n) * t := mul_right_comm _ _ _
    _ < _ := mul_lt_mul_of_pos_right hθ ht

/-- Before the upper endpoint the reversed comparison holds. -/
theorem Rate.before (h : Rate W (-b)) (hb : 0 < b) (hv : v * b < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t → (n : ℝ) < v * t → exp (-θ * t) < W n := by
  filter_upwards [h.limit.eventually_lt_const (neg_neg_of_pos hb),
    (h.limit.const_mul v).eventually_const_lt (show -θ < v * -b by linarith),
    eventually_gt_atTop 0] with n hn hθ hn' t ht htv
  rw [← lt_log_iff_exp_lt (h.pos n)]
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn').ne'
  calc
    _ < v * (log (W n) / n) * t := mul_lt_mul_of_pos_right hθ ht
    _ = v * t * (log (W n) / n) := mul_right_comm _ _ _
    _ < (n : ℝ) * (log (W n) / n) := mul_lt_mul_of_neg_right htv hn
    _ = _ := mul_div_cancel₀ _ hne

/-- Incorporate any pointwise cutoff into the return times. -/
theorem hit_large (hits : Visits Q) (hu : 0 < u) (huv : u < v)
    {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ n : ℕ, u * -log r < n ∧ (n : ℝ) < v * -log r ∧ Q n ∧ P n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have ht : Tendsto (fun r => -log r) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  filter_upwards [ht.eventually (hits u v hu huv),
    (ht.const_mul_atTop hu).eventually (eventually_ge_atTop (N : ℝ))] with r hr hn
  obtain ⟨n, hl, hh, hq⟩ := hr
  exact ⟨n, hl, hh, hq, hN n (Nat.cast_le.mp (hn.trans hl.le))⟩

theorem lower_power (hits : Visits Q) (ha : 0 < a) (hb : 0 < b)
    (hr : Rate R (-a)) (hw : Rate W (-b))
    (lo : ∀ᶠ n in atTop, Q n → ∀ r : ℝ, R n < r → W n ≤ ω r)
    (hθ : b / a < θ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ θ < ω r := by
  have hg : 1 / a < θ / b := by
    rw [div_lt_div_iff₀ ha hb, one_mul]
    exact (div_lt_iff₀ ha).mp hθ
  obtain ⟨u, hu, hu'⟩ := exists_between hg
  obtain ⟨v, huv, hv⟩ := exists_between hu'
  have hp := (one_div_pos.mpr ha).trans hu
  have h := hit_large hits hp huv ((hr.after ha ((div_lt_iff₀ ha).mp hu)).and
    ((hw.before hb ((lt_div_iff₀ hb).mp hv)).and lo))
  filter_upwards [h, Ioo_mem_nhdsGT zero_lt_one] with r hr' hrr
  obtain ⟨n, hl, hh, hq, h₁, h₂, hn⟩ := hr'
  have ht := neg_pos.mpr (log_neg hrr.1 hrr.2)
  have hs : R n < r := by
    simpa only [neg_one_mul, neg_neg, exp_log hrr.1] using h₁ _ ht hl
  refine lt_of_lt_of_le ?_ (hn hq r hs)
  rw [rpow_def_of_pos hrr.1, mul_comm]
  simpa only [neg_mul_neg] using h₂ _ ht hh

theorem upper_power (hits : Visits Q) (ha : 0 < a) (hb : 0 < b)
    (hr : Rate R (-a)) (hw : Rate W (-b))
    (hi : ∀ᶠ n in atTop, Q n → ∀ r : ℝ, 0 < r → r < R n → ω r ≤ W n)
    (hθ : θ < b / a) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ω r < r ^ θ := by
  have hg : max 0 (θ / b) < 1 / a := by
    refine max_lt (one_div_pos.mpr ha) ?_
    rw [div_lt_div_iff₀ hb ha, one_mul]
    exact (lt_div_iff₀ ha).mp hθ
  obtain ⟨u, hu, hu'⟩ := exists_between hg
  obtain ⟨v, huv, hv⟩ := exists_between hu'
  obtain ⟨hp, hθu⟩ := max_lt_iff.mp hu
  have h := hit_large hits hp huv ((hr.before ha ((lt_div_iff₀ ha).mp hv)).and
    ((hw.after hb ((div_lt_iff₀ hb).mp hθu)).and hi))
  filter_upwards [h, Ioo_mem_nhdsGT zero_lt_one] with r hr' hrr
  obtain ⟨n, hl, hh, hq, h₁, h₂, hn⟩ := hr'
  have ht := neg_pos.mpr (log_neg hrr.1 hrr.2)
  have hs : r < R n := by
    simpa only [neg_one_mul, neg_neg, exp_log hrr.1] using h₁ _ ht hh
  refine lt_of_le_of_lt (hn hq r hrr.1 hs) ?_
  rw [rpow_def_of_pos hrr.1, mul_comm]
  simpa only [neg_mul_neg] using h₂ _ ht hl

theorem log_limit_of_powers {p : ℝ}
    (lo : ∀ θ : ℝ, p < θ → ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ θ < ω r)
    (hi : ∀ θ : ℝ, θ < p → ∀ᶠ r : ℝ in 𝓝[>] 0, ω r < r ^ θ) :
    Tendsto (fun r => log (ω r) / log r) (𝓝[>] 0) (𝓝 p) := by
  apply tendsto_order.mpr
  constructor
  · intro θ hθ
    filter_upwards [lo _ (lt_add_one p), hi θ hθ, Ioo_mem_nhdsGT zero_lt_one] with r hl hu hr
    have hp := (rpow_pos_of_pos hr.1 _).trans hl
    have h := log_lt_log hp hu
    rw [log_rpow hr.1] at h
    exact (lt_div_iff_of_neg (log_neg hr.1 hr.2)).mpr h
  · intro θ hθ
    filter_upwards [lo θ hθ, Ioo_mem_nhdsGT zero_lt_one] with r hl hr
    have h := log_lt_log (rpow_pos_of_pos hr.1 _) hl
    rw [log_rpow hr.1] at h
    exact (div_lt_iff_of_neg (log_neg hr.1 hr.2)).mpr h

end InvariantGraphs.DOscillation
