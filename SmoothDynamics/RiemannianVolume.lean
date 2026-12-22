/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Linarith
public import SmoothDynamics.BallVolume

/-!
# Volume growth in Riemannian distance

The metric is supplied by mathlib's Riemannian manifold class. First prove
a pairwise Lipschitz estimate on a neighbourhood for each chart, using near
minimizers of path length. Local density bounds and compactness then give
the uniform ball estimate. No dynamical hypotheses are needed.

The estimate along a path adapts a calculation in Mathlib's
Geometry/Manifold/Riemannian/Basic.lean, copyright (c) 2025 Sébastien Gouëzel.
-/

@[expose] public section

open Bundle Manifold Filter Metric MeasureTheory Set
open scoped NNReal ENNReal Topology ContDiff

namespace SmoothDynamics.RiemannianVolume

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
attribute [local instance] normedSpaceTangentSpaceVectorSpace

set_option backward.isDefEq.respectTransparency false in
/-- Estimate the distance between the chart coordinates of a path's endpoints. -/
theorem chart_dist_le_length (x : M) (γ : ℝ → M) (hγ : CMDiff 1 γ) (C : ℝ≥0)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt H x).source)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderiv% (extChartAt I x) (γ t)‖ₑ < C) :
    edist (extChartAt I x (γ 0)) (extChartAt I x (γ 1)) ≤ C * pathELength I γ 0 1 := by
  let η := extChartAt I x ∘ γ
  have he : CMDiff[Icc 0 1] 1 η :=
    contMDiffOn_extChartAt.comp (I' := I) (t := (chartAt H x).source)
      hγ.contMDiffOn (fun t ht ↦ hs t ht)
  rw [edist_comm, eDist_eq_eNorm_sub]
  calc
    ‖η 1 - η 0‖ₑ ≤ ∫⁻ t in Icc 0 1, ‖derivWithin η (Icc 0 1) t‖ₑ :=
      eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
        (contMDiffOn_iff_contDiffOn.mp he) zero_le_one
    _ = ∫⁻ t in Icc 0 1, ‖mfderiv[Icc 0 1] η t 1‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻ t in Icc 0 1, C * ‖mfderiv[Icc 0 1] γ t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have heq : mfderiv[Icc 0 1] η t =
          (mfderiv% (extChartAt I x) (γ t)) ∘L (mfderiv[Icc 0 1] γ t) := by
        apply mfderiv_comp_mfderivWithin
        · exact mdifferentiableAt_extChartAt (hs t ht)
        · exact (hγ.mdifferentiable one_ne_zero).mdifferentiableOn _ ht
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one _ ht
      have hap : mfderiv[Icc 0 1] η t 1 =
          (mfderiv% (extChartAt I x) (γ t)) (mfderiv[Icc 0 1] γ t 1) := congr($heq 1)
      rw [hap]
      apply (ContinuousLinearMap.le_opENorm _ _).trans
      gcongr
      exact (hC t ht).le
    _ = C * pathELength I γ 0 1 := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        pathELength_eq_lintegral_mfderivWithin_Icc]

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]

set_option backward.isDefEq.respectTransparency false in
/-- Local Lipschitz continuity of an extended chart, with both points varying.
A path of length less than twice the distance between points in the ball of
radius `r / 5` stays in the ball of radius `r` where the derivative is bounded. -/
theorem local_lipschitz_extChartAt (x : M) :
    ∃ (V : Set M) (L : ℝ≥0), x ∈ V ∧ IsOpen V ∧ LipschitzOnWith L (extChartAt I x) V := by
  obtain ⟨C, _, hC⟩ := eventually_eNorm_mfderiv_extChartAt_lt I x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (chart_source_mem_nhds H x) hC)
  refine ⟨ball x (r / 5), C * 2, mem_ball_self (by positivity), isOpen_ball, ?_⟩
  intro y hy z hz
  by_cases hne : y = z
  · simp [hne]
  have hdist : riemannianEDist I y z < ENNReal.ofReal (2 * dist y z) := by
    rw [← IsRiemannianManifold.out, edist_lt_ofReal]
    linarith [dist_pos.mpr hne]
  obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hdist zero_lt_one
  have inside : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x r := by
    intro t ht
    have hyt : edist y (γ t) ≤ pathELength I γ 0 1 := by
      rw [IsRiemannianManifold.out (I := I)]
      exact (riemannianEDist_le_pathELength hγ.contMDiffOn h0 rfl ht.1).trans
        (pathELength_mono le_rfl ht.2)
    have hu := edist_lt_ofReal.mp (hyt.trans_lt hlen)
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle_right y z x, dist_triangle_left (γ t) x y]
  have hcoord := chart_dist_le_length I x γ hγ C
    (fun t ht => (hball (inside t ht)).1) (fun t ht => (hball (inside t ht)).2)
  rw [h0, h1] at hcoord
  apply hcoord.trans
  rw [ENNReal.coe_mul, ENNReal.coe_two, mul_assoc]
  apply mul_le_mul_right
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ← edist_dist] at hlen
  exact hlen.le

end Chart

/-- Restrict a coordinate density to a region where it is bounded. -/
theorem local_domination {M E : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure M} {ν : Measure E}
    {x : M} {s : Set M} {t : Set E} {φ : M → E} {ρ : E → ℝ}
    (hs : IsOpen s) (hx : x ∈ s) (hφ : ContinuousOn φ s)
    (hρ : ContinuousAt ρ (φ x))
    (hmap : (μ.restrict s).map φ =
      (ν.restrict t).withDensity (fun z ↦ ENNReal.ofReal (ρ z))) :
    ∃ (U : Set M) (D : ℝ≥0), x ∈ U ∧ IsOpen U ∧ U ⊆ s ∧
      (μ.restrict U).map φ ≤ (D : ℝ≥0∞) • ν := by
  let d := ρ (φ x) + 1
  have hd : ρ (φ x) < d := by unfold d; linarith
  obtain ⟨r, hr, hbound⟩ := Metric.mem_nhds_iff.mp
    (hρ.preimage_mem_nhds (Iio_mem_nhds hd))
  let B := ball (φ x) r
  let U := φ ⁻¹' B ∩ s
  have hopen : IsOpen U := by
    rw [show U = s ∩ φ ⁻¹' B from inter_comm _ _]
    exact hφ.isOpen_inter_preimage hs isOpen_ball
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  refine ⟨U, d.toNNReal, ⟨mem_ball_self hr, hx⟩, hopen, inter_subset_right, ?_⟩
  have heq : (μ.restrict U).map φ = ((μ.restrict s).map φ).restrict B := by
    rw [Measure.restrict_map_of_aemeasurable (hφ.aemeasurable hs.measurableSet) hB,
      Measure.restrict_restrict' hs.measurableSet]
  rw [heq, hmap, restrict_withDensity hB]
  apply le_trans (b := ((ν.restrict t).restrict B).withDensity
    (fun _ => (d.toNNReal : ℝ≥0∞)))
  · apply withDensity_mono
    filter_upwards [ae_restrict_mem hB] with y hy
    exact ENNReal.ofReal_le_ofReal (show ρ y < d from hbound hy).le
  · rw [withDensity_const]
    intro A
    exact mul_le_mul_right (Measure.restrict_le_self A |>.trans
      (Measure.restrict_le_self A)) _

section Density

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [MeasurableSpace M] [BorelSpace M]

/-- A smooth positive measure is specified by a smooth positive density with
respect to a fixed Haar measure in each preferred chart. -/
def SmoothPositiveVolume (μ : Measure M) (ν : Measure E) : Prop :=
  ∀ x : M, ∃ ρ : E → ℝ,
    ContDiffOn ℝ ∞ ρ (chartAt E x).target ∧ (∀ z ∈ (chartAt E x).target, 0 < ρ z) ∧
    (μ.restrict (chartAt E x).source).map (chartAt E x) =
      (ν.restrict (chartAt E x).target).withDensity (fun z ↦ ENNReal.ofReal (ρ z))

variable [FiniteDimensional ℝ E] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [IsManifold 𝓘(ℝ, E) 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    {μ : Measure M} {ν : Measure E} [ν.IsAddHaarMeasure]

/-- On a compact Riemannian manifold even a continuous coordinate density
suffices. Continuity at the chart centres alone is enough. -/
theorem ball_bound_of_density
    (h : ∀ x : M, ∃ ρ : E → ℝ, ContinuousAt ρ (chartAt E x x) ∧
      (μ.restrict (chartAt E x).source).map (chartAt E x) =
        (ν.restrict (chartAt E x).target).withDensity (fun z ↦ ENNReal.ofReal (ρ z))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, ∀ r : ℝ, 0 < r →
      μ.real (ball x r) ≤ C * r ^ (Module.finrank ℝ E : ℝ) := by
  apply BallVolume.of_compact_charts (ν := ν)
  intro x
  obtain ⟨ρ, hρ, hm⟩ := h x
  obtain ⟨U, D, hx, hu, hus, hd⟩ :=
    local_domination (chartAt E x).open_source (mem_chart_source E x)
      (chartAt E x).continuousOn hρ hm
  obtain ⟨V, L, hy, hv, hl⟩ := local_lipschitz_extChartAt 𝓘(ℝ, E) x
  have hchart : LipschitzOnWith L (chartAt E x) V := hl
  refine ⟨U ∩ V, chartAt E x, L, D, ⟨hx, hy⟩, hu.inter hv, hchart.mono inter_subset_right, ?_⟩
  refine le_trans (Measure.map_mono_of_aemeasurable (Measure.restrict_mono inter_subset_left
    le_rfl) ?_) hd
  exact ((chartAt E x).continuousOn.mono hus).aemeasurable hu.measurableSet

/-- Uniform volume growth with a strictly positive constant, for every radius. -/
theorem positive_ball_bound (h : SmoothPositiveVolume E μ ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, ∀ r : ℝ, 0 < r →
      μ.real (ball x r) ≤ C * r ^ (Module.finrank ℝ E : ℝ) := by
  obtain ⟨C, hc, hC⟩ := ball_bound_of_density E (μ := μ) (ν := ν) (by
    intro x
    obtain ⟨ρ, hρ, _, hm⟩ := h x
    exact ⟨ρ, hρ.continuousOn.continuousAt (chart_target_mem_nhds E x), hm⟩)
  refine ⟨C + 1, by positivity, fun x r hr => (hC x r hr).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Uniform ball growth when the sign of the constant is immaterial. -/
theorem ball_bound (h : SmoothPositiveVolume E μ ν) :
    ∃ C : ℝ, ∀ x : M, ∀ r : ℝ, 0 < r →
      μ.real (ball x r) ≤ C * r ^ (Module.finrank ℝ E : ℝ) := by
  obtain ⟨C, _, hC⟩ := positive_ball_bound E h
  exact ⟨C, hC⟩

end Density

section Euclidean

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

/-- In dimension `d`, use ordinary Lebesgue measure for the chart densities. -/
theorem euclidean_ball_bound {d : ℕ} {M : Type*}
    [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E(d) M] [IsManifold I(d) 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I(d) x)]
    [IsContinuousRiemannianBundle E(d) (fun x : M ↦ TangentSpace I(d) x)]
    [IsRiemannianManifold I(d) M] {μ : Measure M}
    (h : SmoothPositiveVolume E(d) μ volume) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, ∀ r : ℝ, 0 < r →
      μ.real (ball x r) ≤ C * r ^ (d : ℝ) := by
  simpa only [finrank_euclideanSpace_fin] using positive_ball_bound E(d) h

end Euclidean

end SmoothDynamics.RiemannianVolume
