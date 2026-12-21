/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Ball growth from local coordinates

A Lipschitz chart with bounded coordinate density gives an upper volume estimate
on its domain, even for ambient balls centred outside the domain. On a compact
space finitely many such estimates suffice. Neither disjoint charts nor an
inverse Lipschitz estimate is required.
-/

@[expose] public section

open Metric MeasureTheory Set
open scoped NNReal ENNReal

namespace SmoothDynamics.BallVolume

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- An essentially bounded coordinate density gives domination of the coordinate measure. -/
theorem map_le_of_density {s : Set X} {φ : X → E} {ρ : E → ℝ≥0∞} {D : ℝ≥0}
    (hmap : (μ.restrict s).map φ = ν.withDensity ρ)
    (hρ : ∀ᵐ y ∂ν, ρ y ≤ (D : ℝ≥0∞)) :
    (μ.restrict s).map φ ≤ (D : ℝ≥0∞) • ν := by
  rw [hmap, ← withDensity_const]
  exact withDensity_mono hρ

/-- A continuous density on a compact set containing a chart image is bounded
there. Restricting the reference measure to that image can only decrease it. -/
theorem map_le_of_continuous_density [TopologicalSpace E] [T2Space E] [OpensMeasurableSpace E]
    {s : Set X} {φ : X → E} {K : Set E} {ρ : E → ℝ≥0}
    (hsub : φ '' s ⊆ K) (hK : IsCompact K) (hρ : ContinuousOn ρ K)
    (hmap : (μ.restrict s).map φ =
      (ν.restrict (φ '' s)).withDensity (fun y => (ρ y : ℝ≥0∞))) :
    ∃ D : ℝ≥0, (μ.restrict s).map φ ≤ (D : ℝ≥0∞) • ν := by
  obtain ⟨D, hD⟩ := hK.bddAbove_image hρ
  have hbound : ∀ᵐ y ∂ν.restrict (φ '' s), (ρ y : ℝ≥0∞) ≤ (D : ℝ≥0∞) := by
    apply ae_restrict_of_ae_restrict_of_subset hsub
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact ENNReal.coe_le_coe.mpr (hD (mem_image_of_mem ρ hy))
  refine ⟨D, (map_le_of_density hmap hbound).trans ?_⟩
  intro S
  exact mul_le_mul_right (Measure.restrict_le_self S) _

/-- A finite cover converts bounds for individual pieces to a bound for the whole
measure. Overlap only affects the sum of constants. -/
theorem of_finite_cover [MetricSpace X] {ι : Type*} (t : Finset ι) (U : ι → Set X)
    (hcov : univ ⊆ ⋃ i ∈ t, U i) {d : ℝ} {C : ι → ℝ}
    (hbound : ∀ i ∈ t, ∀ x : X, ∀ r : ℝ, 0 < r → μ.real (ball x r ∩ U i) ≤ C i * r ^ d)
    (x : X) (r : ℝ) (hr : 0 < r) :
    μ.real (ball x r) ≤ (∑ i ∈ t, C i) * r ^ d := by
  have heq : ball x r = ⋃ i ∈ t, ball x r ∩ U i := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
      exact mem_iUnion₂.mpr ⟨i, hi, hy, hyi⟩
    · intro hy
      obtain ⟨i, _, h⟩ := mem_iUnion₂.mp hy
      exact h.1
  rw [heq, Finset.sum_mul]
  exact (measureReal_biUnion_finset_le t _).trans
    (Finset.sum_le_sum fun i hi => hbound i hi x r hr)

variable [MetricSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [ν.IsAddHaarMeasure]

/-- Recentring at any point of the intersection costs a factor of two in radius.
No condition on the chart outside its domain is needed. -/
theorem chart_bound {s : Set X} {φ : X → E} {L D : ℝ≥0}
    (hs : MeasurableSet s) (hlip : LipschitzOnWith L φ s)
    (hdom : (μ.restrict s).map φ ≤ (D : ℝ≥0∞) • ν)
    (x : X) {r : ℝ} (hr : 0 < r) :
    μ.real (ball x r ∩ s) ≤
      D * ν.real (ball 0 1) * (2 * (L : ℝ)) ^ Module.finrank ℝ E *
        r ^ (Module.finrank ℝ E : ℝ) := by
  rw [Real.rpow_natCast]
  obtain h | ⟨z, hz, hzs⟩ := (ball x r ∩ s).eq_empty_or_nonempty
  · rw [h, measureReal_empty]
    have := measureReal_nonneg (μ := ν) (s := ball (0 : E) 1)
    positivity
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let B := closedBall (φ z) (2 * (L : ℝ) * r)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hsub : ball x r ∩ s ⊆ φ ⁻¹' B ∩ s := by
    rintro y ⟨hy, hys⟩
    refine ⟨mem_closedBall.mpr ((hlip.dist_le_mul y hys z hzs).trans ?_), hys⟩
    rw [mul_comm 2, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ L.property
    rw [two_mul]
    exact (dist_triangle_right y z x).trans
      (add_le_add (mem_ball.mp hy).le (mem_ball.mp hz).le)
  have hle : μ (ball x r ∩ s) ≤ (D : ℝ≥0∞) * ν B := by
    refine (measure_mono hsub).trans ?_
    rw [← Measure.restrict_apply' hs,
      ← Measure.map_apply_of_aemeasurable (hlip.continuousOn.aemeasurable hs) hB]
    exact hdom B
  have hfin : ν B ≠ ∞ := measure_closedBall_lt_top.ne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hle
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def, ← measureReal_def,
    Measure.addHaar_real_closedBall ν (φ z)
      (show 0 ≤ 2 * (L : ℝ) * r by positivity), mul_pow] at hreal
  exact hreal.trans_eq (by ac_rfl)

/-- Local Lipschitz coordinates with bounded pushforward densities on a compact
space give the uniform ball growth estimate at every positive radius. -/
theorem of_compact_charts [CompactSpace X]
    (h : ∀ x : X, ∃ (U : Set X) (φ : X → E) (L D : ℝ≥0),
      x ∈ U ∧ IsOpen U ∧ LipschitzOnWith L φ U ∧
        (μ.restrict U).map φ ≤ (D : ℝ≥0∞) • ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∀ r : ℝ, 0 < r →
      μ.real (ball x r) ≤ C * r ^ (Module.finrank ℝ E : ℝ) := by
  choose U φ L D hmem hopen hlip hdom using h
  have hcov : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen hcov
  let C := fun i => (D i : ℝ) * ν.real (ball 0 1) * (2 * (L i : ℝ)) ^ Module.finrank ℝ E
  refine ⟨∑ i ∈ t, C i, Finset.sum_nonneg fun i _ => ?_, of_finite_cover t U ht ?_⟩
  · exact mul_nonneg (mul_nonneg (D i).property measureReal_nonneg)
      (pow_nonneg (mul_nonneg (by norm_num) (L i).property) _)
  · exact fun i _ x _ hr => chart_bound (hopen i).measurableSet (hlip i) (hdom i) x hr

/-- A compact base with locally Lipschitz coordinates and continuous coordinate
densities extending to compact neighbourhoods of the images has the desired
upper volume growth in its model dimension. -/
theorem of_continuous_density_charts [CompactSpace X]
    (h : ∀ x : X, ∃ (U : Set X) (φ : X → E) (L : ℝ≥0) (K : Set E) (ρ : E → ℝ≥0),
      x ∈ U ∧ IsOpen U ∧ LipschitzOnWith L φ U ∧ φ '' U ⊆ K ∧ IsCompact K ∧
        ContinuousOn ρ K ∧ (μ.restrict U).map φ =
          (ν.restrict (φ '' U)).withDensity (fun y => (ρ y : ℝ≥0∞))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ∀ r : ℝ, 0 < r →
      μ.real (ball x r) ≤ C * r ^ (Module.finrank ℝ E : ℝ) := by
  apply of_compact_charts (ν := ν)
  intro x
  obtain ⟨U, φ, L, K, ρ, hx, hU, hlip, hsub, hK, hρ, hmap⟩ := h x
  obtain ⟨D, hD⟩ := map_le_of_continuous_density hsub hK hρ hmap
  exact ⟨U, φ, L, D, hx, hU, hlip, hD⟩

end SmoothDynamics.BallVolume
