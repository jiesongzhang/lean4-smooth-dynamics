/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.GrowthTransport
public import SmoothDynamics.LocalDimension
import Mathlib.Tactic.Ring

/-!
# From discrete rates to local dimension

A family of sets of mass `exp (-h n + o(n))`, sandwiched between balls of
radii `exp (-χ n + o(n))` with `χ > 0`, gives local dimension `h / χ`.
The balls and the sets may fluctuate from one step to the next. We use the
last index at which the radius is at least the target scale.

The application to dynamical balls needs their mass rate and geometric
inclusions as inputs. These can be checked on an individual leaf, with a
conditional probability as the measure.

For successive leaves, `exponent_of_relative_bounds` computes a new dimension
from the preceding one and a relative mass rate. The companion theorem
`entropy_increment` recovers the increment identity from two-sided mass
comparisons with a subexponential loss.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped Topology

namespace SmoothDynamics.GrowthTransport

variable {u : ℕ → ℝ} {a : ℝ}

/-- The logarithmic rate in division notation. -/
theorem HasRate.tendsto_log_div (hu : HasRate u a) :
    Tendsto (fun n : ℕ => Real.log (u n) / n) atTop (𝓝 a) := by
  simpa only [div_eq_inv_mul] using hu.2

/-- Shifting the sequence by one time step preserves its logarithmic rate. -/
theorem HasRate.succ (hu : HasRate u a) : HasRate (fun n => u (n + 1)) a := by
  have h : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ) / n) atTop (𝓝 1) := by
    have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self (Nat.cast_pos.mpr hn).ne']
  refine ⟨(tendsto_add_atTop_nat 1).eventually hu.1, ?_⟩
  have ht := (hu.tendsto_log_div.comp (tendsto_add_atTop_nat 1)).mul h
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards with n
  have hn : (↑(n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Function.comp_apply, div_mul_div_cancel₀ hn, div_eq_inv_mul]

/-- Strictly negative exponential growth forces convergence to zero. -/
theorem HasRate.tendsto_zero (hu : HasRate u a) (ha : a < 0) : Tendsto u atTop (𝓝 0) := by
  apply (Real.tendsto_exp_atBot.comp
    (hu.tendsto_log_div.neg_mul_atTop ha tendsto_natCast_atTop_atTop)).congr'
  filter_upwards [hu.1, eventually_gt_atTop 0] with n hn hn'
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn').ne'
  rw [Function.comp_apply, div_mul_cancel₀ _ hne, Real.exp_log hn]

/-- Masses multiply while their logarithmic rates add. -/
theorem HasRate.mul {v : ℕ → ℝ} {b : ℝ} (hu : HasRate u a) (hv : HasRate v b) :
    HasRate (fun n => u n * v n) (a + b) := by
  refine ⟨(hu.1.and hv.1).mono fun _ hn => mul_pos hn.1 hn.2, (hu.2.add hv.2).congr' ?_⟩
  filter_upwards [hu.1, hv.1] with n hn hn'
  rw [Real.log_mul hn.ne' hn'.ne', mul_add]

end SmoothDynamics.GrowthTransport

namespace SmoothDynamics.LocalDimension

open GrowthTransport

/-- A local exponent determines the mass rate along any exponentially shrinking scales. -/
theorem HasExponent.hasRate {u : ℝ → ℝ} {d χ : ℝ} {r : ℕ → ℝ} (hu : HasExponent u d)
    (hχ : 0 < χ) (hr : HasRate r (-χ)) : HasRate (fun n => u (r n)) (d * -χ) := by
  have ht : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr.tendsto_zero (neg_lt_zero.mpr hχ), hr.1⟩
  refine ⟨ht.eventually hu.1, ((hu.2.comp ht).mul hr.tendsto_log_div).congr' ?_⟩
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))]
    with n hn
  rw [Function.comp_apply, div_mul_div_cancel₀ (Real.log_neg hn.1 hn.2).ne, div_eq_inv_mul]

end SmoothDynamics.LocalDimension

namespace SmoothDynamics.EntropyDimension

open GrowthTransport LocalDimension

variable {r s a b : ℕ → ℝ} {χ h : ℝ}

/-- Every sufficiently small positive scale falls between consecutive radii.
The index tends to infinity, even when the radii are not monotone. -/
theorem exists_crossing (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < r n) :
    ∃ k : ℝ → ℕ, Tendsto k (𝓝[>] 0) atTop ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), r (k t + 1) < t ∧ t ≤ r (k t) := by
  let A (t : ℝ) := {n : ℕ | t ≤ r n}
  have hb {t : ℝ} (ht : 0 < t) : BddAbove (A t) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually_lt_const ht)
    exact ⟨N, fun n hn => le_of_not_gt fun h => not_lt_of_ge hn (hN _ h.le)⟩
  refine ⟨fun t => sSup (A t), Filter.tendsto_atTop.mpr fun i => ?_, ?_⟩
  · obtain ⟨j, hj, hj'⟩ := (hp.and (eventually_ge_atTop i)).exists
    filter_upwards [Ioo_mem_nhdsGT hj] with t ht
    exact hj'.trans (le_csSup (hb ht.1) ht.2.le)
  · obtain ⟨j, hj⟩ := hp.exists
    filter_upwards [Ioo_mem_nhdsGT hj] with t ht
    refine ⟨lt_of_not_ge fun h => ?_, Nat.sSup_mem (s := A t) ⟨j, ht.2.le⟩ (hb ht.1)⟩
    exact (Nat.lt_succ_self _).not_ge (le_csSup (hb ht.1) h)

/-- At a crossing, the logarithm of the target scale per unit time tends to `-χ`. -/
theorem crossing_rate (hr : HasRate r (-χ)) {k : ℝ → ℕ}
    (hk : Tendsto k (𝓝[>] 0) atTop)
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), r (k t + 1) < t ∧ t ≤ r (k t)) :
    Tendsto (fun t => Real.log t / k t) (𝓝[>] 0) (𝓝 (-χ)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hr.succ.tendsto_log_div.comp hk) (hr.tendsto_log_div.comp hk)
  · filter_upwards [hk.eventually hr.succ.1, hb] with t ht ht'
    exact div_le_div_of_nonneg_right (Real.log_le_log ht ht'.1.le) (Nat.cast_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, hb] with t ht ht'
    exact div_le_div_of_nonneg_right (Real.log_le_log ht ht'.2) (Nat.cast_nonneg _)

/-- Reading masses at times that follow the given scale has exponent `h / χ`. -/
theorem exponent_at_times (hχ : 0 < χ) (ha : HasRate a (-h)) {k : ℝ → ℕ}
    (hk : Tendsto k (𝓝[>] 0) atTop)
    (ht : Tendsto (fun t => Real.log t / k t) (𝓝[>] 0) (𝓝 (-χ))) :
    HasExponent (fun t => a (k t)) (h / χ) := by
  refine ⟨hk.eventually ha.1, ?_⟩
  have H := (ha.tendsto_log_div.comp hk).div ht (neg_ne_zero.mpr hχ.ne')
  rw [neg_div_neg_eq] at H
  apply H.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with t ht'
  exact div_div_div_cancel_right₀ (Nat.cast_pos.mpr ht').ne' _ _

/-- Interpolate two independent sequences of mass estimates for a nondecreasing
profile. The radii in the two estimates can differ by subexponential factors. -/
theorem exponent_of_bounds {u : ℝ → ℝ} (hu : Monotone u) (hχ : 0 < χ)
    (hr : HasRate r (-χ)) (hs : HasRate s (-χ))
    (ha : HasRate a (-h)) (hb : HasRate b (-h))
    (hl : ∀ᶠ n in atTop, a n ≤ u (s n)) (hh : ∀ᶠ n in atTop, u (r n) ≤ b n) :
    HasExponent u (h / χ) := by
  obtain ⟨i, hi, hir⟩ := exists_crossing (hr.tendsto_zero (neg_lt_zero.mpr hχ)) hr.1
  obtain ⟨j, hj, hjs⟩ := exists_crossing (hs.tendsto_zero (neg_lt_zero.mpr hχ)) hs.1
  have h₁ := exponent_at_times hχ ha.succ hj (crossing_rate hs hj hjs)
  have h₂ := exponent_at_times hχ hb hi (crossing_rate hr hi hir)
  apply h₁.squeeze h₂
  filter_upwards [hir, hjs, hi.eventually hh,
    hj.eventually ((tendsto_add_atTop_nat 1).eventually hl)] with t ht ht' h₃ h₄
  exact ⟨h₄.trans (hu ht'.1.le), (hu ht.2).trans h₃⟩

/-- An exponential radius rate and a mass rate along just that sequence suffice
to obtain the limit through all positive radii. -/
theorem exponent_of_rates {u : ℝ → ℝ} (hu : Monotone u) (hχ : 0 < χ)
    (hr : HasRate r (-χ)) (hm : HasRate (fun n => u (r n)) (-h)) :
    HasExponent u (h / χ) :=
  exponent_of_bounds hu hχ hr hr hm hm (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl)

variable {u v : ℝ → ℝ} {d e : ℝ}

/-- Pass from one mass profile to the next. If `u` has exponent `d` and the
comparison factors have rate `-h`, the exponent of `v` exists and is `d + h / χ`.
Only the new profile needs to be monotone. -/
theorem exponent_of_relative_bounds (hu : HasExponent u d) (hv : Monotone v) (hχ : 0 < χ)
    (hr : HasRate r (-χ)) (hs : HasRate s (-χ)) (ha : HasRate a (-h)) (hb : HasRate b (-h))
    (hl : ∀ᶠ n in atTop, u (r n) * a n ≤ v (s n))
    (hh : ∀ᶠ n in atTop, v (r n) ≤ u (s n) * b n) :
    HasExponent v (d + h / χ) := by
  have hm : d * -χ + -h = -(d * χ + h) := by ring
  rw [show d + h / χ = (d * χ + h) / χ by rw [add_div, mul_div_cancel_right₀ _ hχ.ne']]
  apply exponent_of_bounds hv hχ hr hs _ _ hl hh
  · rw [← hm]
    exact (hu.hasRate hχ hr).mul ha
  · rw [← hm]
    exact (hu.hasRate hχ hs).mul hb

/-- For successive ball profiles `u, v` and cylinder masses `a, b`, a two-sided
comparison with subexponential loss `c` gives the entropy increment identity.
The comparisons are cross-multiplied to avoid division by small masses. -/
theorem entropy_increment {h₀ h₁ : ℝ} {c : ℕ → ℝ}
    (hu : HasExponent u d) (hv : HasExponent v e) (hχ : 0 < χ)
    (hr : HasRate r (-χ)) (hs : HasRate s (-χ))
    (ha : HasRate a (-h₀)) (hb : HasRate b (-h₁)) (hc : HasRate c 0)
    (hl : ∀ᶠ n in atTop, u (r n) * b n ≤ c n * (v (s n) * a n))
    (hh : ∀ᶠ n in atTop, v (r n) * a n ≤ c n * (u (s n) * b n)) :
    h₁ - h₀ = χ * (e - d) := by
  have h₁' := ((hu.hasRate hχ hr).mul hb).le_of_tempered ((hv.hasRate hχ hs).mul ha) hc hl
  have h₂' := ((hv.hasRate hχ hr).mul ha).le_of_tempered ((hu.hasRate hχ hs).mul hb) hc hh
  calc
    h₁ - h₀ = d * -χ - (d * -χ + -h₁) - h₀ := by ring
    _ = d * -χ - (e * -χ + -h₀) - h₀ := by rw [le_antisymm h₁' h₂']
    _ = χ * (e - d) := by ring

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {x : X}

/-- Apply the rate criterion to sets such as cylinders or dynamical balls.
The sets need not be nested. Only eventual inner and outer ball comparisons
are required, with the same strictly negative logarithmic radius rate. -/
theorem localDimension_of_sets {D : ℕ → Set X} (hχ : 0 < χ)
    (hr : HasRate r (-χ)) (hs : HasRate s (-χ)) (hm : HasRate (fun n => μ.real (D n)) (-h))
    (hin : ∀ᶠ n in atTop, ball x (r n) ⊆ D n)
    (hout : ∀ᶠ n in atTop, D n ⊆ ball x (s n)) :
    HasLocalDimension μ x (h / χ) := by
  apply exponent_of_bounds (fun _ _ hp => measureReal_mono (ball_subset_ball hp)) hχ hr hs hm hm
  · exact hout.mono fun _ h' => measureReal_mono h'
  · exact hin.mono fun _ h' => measureReal_mono h'

/-- Local dimension from the mass rate on a possibly nonmonotone sequence of balls. -/
theorem localDimension_of_rates (hχ : 0 < χ) (hr : HasRate r (-χ))
    (hm : HasRate (fun n => μ.real (ball x (r n))) (-h)) :
    HasLocalDimension μ x (h / χ) :=
  exponent_of_rates (fun _ _ hp => measureReal_mono (ball_subset_ball hp)) hχ hr hm

end SmoothDynamics.EntropyDimension
