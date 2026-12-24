module

public import PesinBridge.DOscillationVisit
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise logarithmic oscillation in Theorem D

The two return sets and all four constants can be chosen independently.
In particular one may use the full time axis for the upper estimate.
The only recurrence used is the multiplicative-window consequence of
positive Birkhoff frequency, supplied by `ReturnWindow.hit` or
`ReturnWindow.ae_hit`.
-/

@[expose] public section

open Filter Topology Real SmoothDynamicsErgodic.ReturnWindow

namespace InvariantGraphs.DOscillation

variable {Ju Jc : ℕ → ℝ} {Q U : ℕ → Prop} {ω : ℝ → ℝ} {a c C δ K η : ℝ}

/-- Evaluate the upper estimate at the cutoff. The accumulated center
Jacobians and the final center Jacobian then have the same denominator. -/
theorem bound_at_cutoff {n : ℕ} {r : ℝ} (hu : 0 < Ju n) (hv : ∀ i, 0 < Jc i)
    (hK : 0 < K) (hr : r < η / Ju n) :
    K * (r + 1 / (Ju n / Jc n) + r * ∑ i ∈ Finset.range n, Jc i) ≤
    K * ((η + Jc n + η * ∑ i ∈ Finset.range n, Jc i) / Ju n) := by
  apply mul_le_mul_of_nonneg_left _ hK.le
  have hs : 0 ≤ ∑ i ∈ Finset.range n, Jc i :=
    Finset.sum_nonneg fun i _ => (hv i).le
  calc
    _ ≤ η / Ju n + 1 / (Ju n / Jc n) + η / Ju n * ∑ i ∈ Finset.range n, Jc i :=
      add_le_add (add_le_add_left hr.le _) (mul_le_mul_of_nonneg_right hr.le hs)
    _ = _ := by
      have hp := hv n
      field_simp

/-- A lower witness at return times gives the lower power estimate for
every sufficiently small radius. -/
theorem witness_power (ha : c < a) (hc : 0 ≤ c) (hu : Rate Ju a) (hv : Rate Jc c)
    (hits : Visits Q) (hC : 0 < C) (hδ : 0 < δ)
    (lo : ∀ᶠ n in atTop, Q n → ∀ r : ℝ, C / Ju n < r → δ / (Ju n / Jc n) ≤ ω r)
    {θ : ℝ} (hθ : (a - c) / a < θ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ θ < ω r := by
  have hR := (Rate.const hC).div hu
  have hW := (Rate.const hδ).div (hu.div hv)
  rw [zero_sub] at hR hW
  exact lower_power hits (hc.trans_lt ha) (sub_pos.mpr ha) hR hW lo hθ

/-- The slope estimate implies the upper power estimate. It suffices for
the slope estimate to hold on a separate set of return times. -/
theorem slope_power (ha : c < a) (hc : 0 ≤ c) (hu : Rate Ju a) (hv : Rate Jc c)
    (hits : Visits U) (hK : 0 < K) (hη : 0 < η)
    (hi : ∀ᶠ n in atTop, U n → ∀ r : ℝ, 0 < r → r * Ju n ≤ η →
      ω r ≤ K * (r + 1 / (Ju n / Jc n) + r * ∑ i ∈ Finset.range n, Jc i))
    {θ : ℝ} (hθ : θ < (a - c) / a) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ω r < r ^ θ := by
  have hR := (Rate.const hη).div hu
  have hW := (Rate.const hK).mul ((hv.accumulated hc hη).div hu)
  rw [zero_sub] at hR
  rw [zero_add, ← neg_sub a c] at hW
  refine upper_power hits (hc.trans_lt ha) (sub_pos.mpr ha) hR hW ?_ hθ
  filter_upwards [hi] with n hn hq r hr hr'
  exact (hn hq r hr ((lt_div_iff₀ (hu.pos n)).mp hr').le).trans
    (bound_at_cutoff (hu.pos n) hv.pos hK hr')

/-- A version with two independent return sets, also valid at c = 0. -/
theorem log_limit_of_rates (hc : 0 ≤ c) (ha : c < a)
    (hu : Rate Ju a) (hv : Rate Jc c) (hits : Visits Q) (upper : Visits U)
    (hC : 0 < C) (hδ : 0 < δ) (hK : 0 < K) (hη : 0 < η)
    (lo : ∀ᶠ n in atTop, Q n → ∀ r : ℝ, C / Ju n < r → δ / (Ju n / Jc n) ≤ ω r)
    (hi : ∀ᶠ n in atTop, U n → ∀ r : ℝ, 0 < r → r * Ju n ≤ η →
      ω r ≤ K * (r + 1 / (Ju n / Jc n) + r * ∑ i ∈ Finset.range n, Jc i)) :
    Tendsto (fun r => log (ω r) / log r) (𝓝[>] 0) (𝓝 (1 - c / a)) := by
  rw [← div_self (hc.trans_lt ha).ne', ← sub_div]
  exact log_limit_of_powers (fun _ => witness_power ha hc hu hv hits hC hδ lo)
    (fun _ => slope_power ha hc hu hv upper hK hη hi)

/-- Pointwise formula for the logarithmic oscillation. No monotonicity
of the oscillation or pointwise bounds on one-step Jacobians are used. -/
theorem log_limit (hc : 0 < c) (ha : c < a)
    (hu : ∀ n, 0 < Ju n) (hv : ∀ n, 0 < Jc n)
    (tu : Tendsto (fun n => log (Ju n) / (n : ℝ)) atTop (𝓝 a))
    (tv : Tendsto (fun n => log (Jc n) / (n : ℝ)) atTop (𝓝 c))
    (hits : Visits Q) (hC : 0 < C) (hδ : 0 < δ) (hK : 0 < K) (hη : 0 < η)
    (lo : ∀ᶠ n in atTop, Q n → ∀ r : ℝ, C / Ju n < r → δ / (Ju n / Jc n) ≤ ω r)
    (hi : ∀ᶠ n in atTop, Q n → ∀ r : ℝ, 0 < r → r * Ju n ≤ η →
      ω r ≤ K * (r + 1 / (Ju n / Jc n) + r * ∑ i ∈ Finset.range n, Jc i)) :
    Tendsto (fun r => log (ω r) / log r) (𝓝[>] 0) (𝓝 (1 - c / a)) :=
  log_limit_of_rates hc.le ha ⟨hu, tu⟩ ⟨hv, tv⟩ hits hits hC hδ hK hη lo hi

end InvariantGraphs.DOscillation
