/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import ErgodicTheory.Ergodic.Birkhoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Visits on every large multiplicative time interval

For a positive measure target the difference of two Birkhoff sums grows
linearly. The time parameter can be real, as required at logarithmic scales.
-/

@[expose] public section

open Filter Set MeasureTheory ErgodicTheory
open scoped Topology

namespace SmoothDynamicsErgodic.ReturnWindow

variable {X : Type*} {T : X → X} {x : X} {g : X → ℝ} {L u v : ℝ}

/-- A prefix on the real time axis, normalized by the full time. -/
theorem scaled_sum (h : Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 L))
    (hu : 0 < u) :
    Tendsto (fun t : ℝ => birkhoffSum T g ⌊u*t⌋₊ x / t) atTop (𝓝 (u * L)) := by
  have hn := tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hu)
  refine ((tendsto_nat_floor_mul_div_atTop hu.le).mul (h.comp hn)).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with t ht
  have hn' : (⌊u*t⌋₊ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < ⌊u*t⌋₊ from ht)).ne'
  simp only [Function.comp_apply, id_eq, birkhoffAverage, smul_eq_mul]
  field_simp

/-- A positive limiting mean forces a nonzero summand in each window. -/
theorem hit (h : Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 L))
    (hL : 0 < L) (hu : 0 < u) (huv : u < v) :
    ∀ᶠ t : ℝ in atTop, ∃ n : ℕ, u*t < n ∧ (n : ℝ) < v*t ∧ g (T^[n] x) ≠ 0 := by
  obtain ⟨w, huw, hwv⟩ := exists_between huv
  have hw := hu.trans huw
  have hl := (scaled_sum h (hw.trans hwv)).sub (scaled_sum h hw)
  have hs := hl.eventually_const_lt (sub_pos.mpr (mul_lt_mul_of_pos_right hwv hL))
  filter_upwards [hs, eventually_gt_atTop (0 : ℝ),
    (tendsto_id.const_mul_atTop (sub_pos.mpr huw)).eventually (eventually_gt_atTop 1)]
      with t ht ht' hh
  have hle := Nat.floor_mono (mul_le_mul_of_nonneg_right hwv.le ht'.le)
  have hp : 0 < birkhoffSum T g ⌊v*t⌋₊ x - birkhoffSum T g ⌊w*t⌋₊ x := by
    rw [← sub_div] at ht
    exact (div_pos_iff_of_pos_right ht').mp ht
  have he : birkhoffSum T g ⌊v*t⌋₊ x - birkhoffSum T g ⌊w*t⌋₊ x =
      ∑ j ∈ Finset.Ico ⌊w*t⌋₊ ⌊v*t⌋₊, g (T^[j] x) := by
    rw [sub_eq_iff_eq_add, add_comm, birkhoffSum, birkhoffSum]
    exact (Finset.sum_range_add_sum_Ico _ hle).symm
  rw [he] at hp
  obtain ⟨n, hn, hgn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hn
  have hlow : u*t < (⌊w*t⌋₊ : ℝ) := by
    change 1 < (w-u)*t at hh
    linarith [Nat.lt_floor_add_one (w*t)]
  exact ⟨n, hlow.trans_le (Nat.cast_le.mpr h₁),
    (Nat.cast_lt.mpr h₂).trans_le (Nat.floor_le (mul_nonneg (hw.trans hwv).le ht'.le)), hgn⟩

/-- The full-measure set of initial conditions works simultaneously for
all choices of endpoints, without intersecting uncountably many sets. -/
theorem ae_hit [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Q : Set X} (hT : Ergodic T μ) (hQ : MeasurableSet Q) (hp : 0 < μ Q) :
    ∀ᵐ x ∂μ, ∀ u v : ℝ, 0 < u → u < v →
      ∀ᶠ t : ℝ in atTop, ∃ n : ℕ, u*t < n ∧ (n : ℝ) < v*t ∧ T^[n] x ∈ Q := by
  have h := tendsto_birkhoffAverage_ae_integral hT
    (show Integrable (Q.indicator (1 : X → ℝ)) μ from (integrable_const _).indicator hQ)
  rw [integral_indicator_one hQ] at h
  filter_upwards [h] with x hx u v hu huv
  filter_upwards [hit hx (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)) hu huv] with t ht
  obtain ⟨n, h₁, h₂, hn⟩ := ht
  exact ⟨n, h₁, h₂, by_contra fun h' => hn (indicator_of_notMem h' _)⟩

open Real

variable {α β c C θ : ℝ} {ω : ℝ → ℝ}

/-- A single visit at some time in each logarithmic window suffices. -/
def Visits (P : ℕ → Prop) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v →
    ∀ᶠ t : ℝ in atTop, ∃ n : ℕ, u*t < n ∧ (n : ℝ) < v*t ∧ P n

private theorem eventually_linear {a b : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, b < a*t :=
  (tendsto_id.const_mul_atTop ha).eventually (eventually_gt_atTop _)

private theorem time_limit : Tendsto (fun r => -log r) (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

/-- Interpolate lower estimates along visits. The constants may depend
on the target and on the center. No regularity of the function except
monotonicity on positive radii is used. -/
theorem Visits.lower {P : ℕ → Prop} (hits : Visits P) (hm : MonotoneOn ω (Ioi 0))
    (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) (hc : 0 < c)
    (hθ : β / α < θ)
    (h : ∀ᶠ n : ℕ in atTop, P n → c * exp (-β * n) ≤ ω (C * exp (-α * n))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ θ < ω r := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hgap : 1 / α < θ / β := by
    rw [div_lt_div_iff₀ hα hβ, one_mul]
    exact (div_lt_iff₀ hα).mp hθ
  obtain ⟨u, hu, hu'⟩ := exists_between hgap
  obtain ⟨v, hv, hv'⟩ := exists_between hu'
  have up : 0 < u := (by positivity : 0 < 1/α).trans hu
  have g₁ : 0 < u*α-1 := sub_pos.mpr ((div_lt_iff₀ hα).mp hu)
  have g₂ : 0 < θ-v*β := sub_pos.mpr ((lt_div_iff₀ hβ).mp hv')
  have hall : ∀ᶠ t : ℝ in atTop, exp (-t*θ) < ω (exp (-t)) := by
    filter_upwards [hits u v up hv, eventually_linear (b := N) up,
      eventually_linear (b := log C) g₁, eventually_linear (b := -log c) g₂]
      with t ht hn hg₁ hg₂
    obtain ⟨n, hun, hnv, hp⟩ := ht
    have hn' : N ≤ n := Nat.cast_le.mp (hn.trans hun).le
    have he : C * exp (-α * n) ≤ exp (-t) := by
      conv_lhs => lhs; rw [← exp_log hC]
      rw [← exp_add, exp_le_exp]
      linarith only [hg₁, mul_lt_mul_of_pos_left hun hα]
    refine lt_of_lt_of_le ?_ ((hN n hn' hp).trans
      (hm (show 0 < _ by positivity) (exp_pos _) he))
    conv_rhs => lhs; rw [← exp_log hc]
    rw [← exp_add, exp_lt_exp]
    linarith only [hg₂, mul_lt_mul_of_pos_left hnv hβ]
  filter_upwards [time_limit.eventually hall, self_mem_nhdsWithin] with r hr hr'
  simpa only [neg_neg, exp_log (show 0 < r from hr'), rpow_def_of_pos (show 0 < r from hr')]
    using hr

/-- Interpolate upper estimates along visits, using an earlier time. -/
theorem Visits.upper {P : ℕ → Prop} (hits : Visits P) (hm : MonotoneOn ω (Ioi 0))
    (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) (hc : 0 < c)
    (hθ : θ < β / α)
    (h : ∀ᶠ n : ℕ in atTop, P n → ω (C * exp (-α * n)) ≤ c * exp (-β * n)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ω r < r ^ θ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hgap : max 0 (θ/β) < 1 / α := by
    refine max_lt (by positivity) ?_
    rw [div_lt_div_iff₀ hβ hα, one_mul]
    exact (lt_div_iff₀ hα).mp hθ
  obtain ⟨u, hu, hu'⟩ := exists_between hgap
  obtain ⟨v, hv, hv'⟩ := exists_between hu'
  obtain ⟨up, hu''⟩ := max_lt_iff.mp hu
  have g₁ : 0 < 1-v*α := sub_pos.mpr ((lt_div_iff₀ hα).mp hv')
  have g₂ : 0 < u*β-θ := sub_pos.mpr ((div_lt_iff₀ hβ).mp hu'')
  have hall : ∀ᶠ t : ℝ in atTop, ω (exp (-t)) < exp (-t*θ) := by
    filter_upwards [hits u v up hv, eventually_linear (b := N) up,
      eventually_linear (b := -log C) g₁, eventually_linear (b := log c) g₂]
      with t ht hn hg₁ hg₂
    obtain ⟨n, hun, hnv, hp⟩ := ht
    have hn' : N ≤ n := Nat.cast_le.mp (hn.trans hun).le
    have he : exp (-t) ≤ C * exp (-α * n) := by
      conv_rhs => lhs; rw [← exp_log hC]
      rw [← exp_add, exp_le_exp]
      linarith only [hg₁, mul_lt_mul_of_pos_left hnv hα]
    refine lt_of_le_of_lt ((hm (exp_pos _) (show 0 < _ by positivity) he).trans
      (hN n hn' hp)) ?_
    conv_lhs => lhs; rw [← exp_log hc]
    rw [← exp_add, exp_lt_exp]
    linarith only [hg₂, mul_lt_mul_of_pos_left hun hβ]
  filter_upwards [time_limit.eventually hall, self_mem_nhdsWithin] with r hr hr'
  simpa only [neg_neg, exp_log (show 0 < r from hr'), rpow_def_of_pos (show 0 < r from hr')]
    using hr

end SmoothDynamicsErgodic.ReturnWindow
