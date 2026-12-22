/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded velocities on a closed time interval

The velocity may be supplied separately at each time. This form also
applies to a derivative obtained from a lifted local coordinate.
-/

@[expose] public section

open Set

namespace SmoothDynamics

theorem slope_bound {u : ℝ → ℝ} {L a b : ℝ}
    (hu : ∀ t ∈ Icc a b, ∃ k : ℝ, HasDerivAt u k t ∧ |k| ≤ L) :
    ContinuousOn u (Icc a b) ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |u x - u y| ≤ L * |x-y| := by
  have hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ u t :=
    fun t ht => ((hu t ht).choose_spec.1).differentiableAt
  have hb : ∀ t ∈ Icc a b, ‖deriv u t‖ ≤ L := by
    intro t ht
    obtain ⟨k, hk, hb⟩ := hu _ ht
    rwa [hk.deriv, Real.norm_eq_abs]
  refine ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt, fun x hx y hy => ?_⟩
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Icc _ _) hy hx

end SmoothDynamics
