/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import ErgodicTheory.Multifractal.HausdorffDimension
public import SmoothDynamics.LocalDimension
public import SmoothDynamics.ConditionalTower

/-!
# Exact dimensionality of conditional measures

A local dimension statement at the center of a conditional law is promoted
to exact dimensionality at almost every point of almost every plaque. Both
Hausdorff dimensions of each such conditional measure agree with this exponent.
The case of zero entropy is included because `HasLocalDimension` explicitly
requires positive masses at small scales.
-/

@[expose] public section

open MeasureTheory Filter Metric TopologicalSpace
open scoped Topology ENNReal
open SmoothDynamics.LocalDimension SmoothDynamics.ConditionalPlaques
open SmoothDynamics.ConditionalTower ErgodicTheory.Multifractal

namespace SmoothDynamicsErgodic

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ] {d : ℝ}

/-- A probability with an almost everywhere constant local dimension has
both Hausdorff dimensions equal to that constant, including dimension zero. -/
theorem dimensions_of_exact (h : ∀ᵐ x ∂μ, HasLocalDimension μ x d) :
    measureDimH μ = ENNReal.ofReal d ∧ measureLowerDimH μ = ENNReal.ofReal d := by
  have hc := h.mono fun _ hx => hasLocalDimension_iff_closedBall.mp hx
  have hlo := le_measureLowerDimH_of_ae_tendsto (hc.mono fun _ hx => hx.2)
  have hmid := measureLowerDimH_le_measureDimH μ
  suffices hhi : measureDimH μ ≤ ENNReal.ofReal d from
    ⟨le_antisymm hhi (hlo.trans hmid), le_antisymm (hmid.trans hhi) hlo⟩
  let S := {x | HasExponent (fun r => μ.real (closedBall x r)) d}
  have hs : μ Sᶜ = 0 := ae_iff.mp hc
  refine (iInf₂_le S hs).trans ?_
  have hlim : Tendsto ENNReal.ofReal (𝓝[>] (max d 0)) (𝓝 (ENNReal.ofReal d)) := by
    simpa using (ENNReal.continuous_ofReal.tendsto (max d 0)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (max d 0)))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with q (hq : max d 0 < q)
  apply dimH_le_of_fine_cover_mass_lower (μ := μ) (le_max_right d 0 |>.trans hq.le)
  intro x hx
  apply exists_fine_ball_lower_of_tendsto ((le_max_left d 0).trans_lt hq) _ hx.2
  intro r hr
  obtain ⟨s, hs', hs''⟩ := (hx.1.and (Ioc_mem_nhdsGT hr)).exists
  exact (ENNReal.toReal_pos_iff.mp hs').1.trans_le
    (measure_mono (closedBall_subset_closedBall hs''.2))

variable [StandardBorelSpace X] {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y] {a : X → Y}

/-- Local dimension at the center implies exact dimensionality on almost
every plaque and determines the upper and lower Hausdorff dimensions of
its conditional law. This is a statement about conditional measures. -/
theorem exact_on_plaques (ha : Measurable a)
    (h : ∀ᵐ x ∂μ, HasLocalDimension (law μ a x) x d) :
    ∀ᵐ x ∂μ, (∀ᵐ z ∂law μ a x, HasLocalDimension (law μ a x) z d) ∧
      measureDimH (law μ a x) = ENNReal.ofReal d ∧
      measureLowerDimH (law μ a x) = ENNReal.ofReal d := by
  filter_upwards [ae_ae_condExpKernel ha.comap_le h, ae_same_label (μ := μ) ha]
    with x hx hs
  have hlocal : ∀ᵐ z ∂law μ a x, HasLocalDimension (law μ a x) z d := by
    filter_upwards [hx, hs] with z hz he
    rwa [← law_eq_of_label_eq (μ := μ) he]
  exact ⟨hlocal, dimensions_of_exact hlocal⟩

end SmoothDynamicsErgodic
