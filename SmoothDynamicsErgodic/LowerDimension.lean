/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import ErgodicTheory.Multifractal.HausdorffDimension
public import SmoothDynamics.GraphDimension

/-!
# Upper bounds on ball mass from lower Hausdorff dimension

A finite measure need not be exact dimensional, nor satisfy a uniform
Frostman estimate. Exponents strictly below its lower Hausdorff dimension
nevertheless give power bounds at almost every center, with a radius allowed
to depend on the center. The argument uses a fine cover of the exceptional
set and works with outer measure throughout.
-/

@[expose] public section

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open scoped Topology ENNReal
open SmoothDynamics.GraphDimension

namespace SmoothDynamicsErgodic

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {a d : ℝ}

/-- At any nonnegative exponent below the lower Hausdorff dimension, balls
with mass above the corresponding power cannot recur at almost every center. -/
theorem ae_ball_bound_of_lt_lowerHD (ha : 0 ≤ a)
    (hd : ENNReal.ofReal a < lowerHD μ) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (ball x r) ≤ r ^ a := by
  rw [ae_iff]
  by_contra h
  apply hd.not_ge
  refine (lowerHD_le_dimH (pos_iff_ne_zero.mpr h)).trans
    (dimH_le_of_fine_cover_mass_lower (μ := μ) ha ?_)
  intro x hx ε hε
  obtain ⟨r, hr, h0, hle⟩ := ((not_eventually.mp hx).and_eventually
    (Ioc_mem_nhdsGT hε)).exists
  refine ⟨r, h0, hle, ?_⟩
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
  exact (not_le.mp hr).le.trans (measureReal_mono ball_subset_closedBall)

/-- A version valid also at dimension zero. The factor `max 1 (μ.real univ)`
is only needed when the test exponent is nonpositive and the measure is
not a probability. -/
theorem ae_ball_bound_of_lowerHD (hd : ENNReal.ofReal d ≤ lowerHD μ) (ha : a < d) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (ball x r) ≤ max 1 (μ.real univ) * r ^ a := by
  rcases le_total a 0 with h | h
  · refine ae_of_all _ fun x => ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    refine (measureReal_mono (μ := μ) (subset_univ _)).trans ?_
    apply (le_max_right _ _).trans
    apply le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _))
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le h
  · have hlt := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h).mpr ha).trans_le hd
    filter_upwards [ae_ball_bound_of_lt_lowerHD h hlt] with x hx
    filter_upwards [hx, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    exact hr.trans (le_mul_of_one_le_left (Real.rpow_nonneg hr0.le _) (le_max_left _ _))

end SmoothDynamicsErgodic
