/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Transport of local dimension

A logarithmic scaling limit is unchanged by bounded multiplicative distortions of
both mass and radius. This transfers local dimensions between open and closed
balls, to measures restricted to a neighbourhood, and through changes of coordinates.
The positivity condition rules out the artificial zero exponent one would obtain
from `Real.log 0 = 0` outside the support.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace SmoothDynamics.LocalDimension

/-- A positive mass profile near zero with logarithmic exponent `d`. -/
def HasExponent (u : ℝ → ℝ) (d : ℝ) : Prop :=
  (∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < u r) ∧
    Tendsto (fun r => Real.log (u r) / Real.log r) (𝓝[>] 0) (𝓝 d)

variable {u v w : ℝ → ℝ} {d : ℝ}

/-- Positive constant factors in mass and radius do not affect the exponent. -/
theorem HasExponent.rescale (h : HasExponent u d) {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    HasExponent (fun r => A * u (c * r)) d := by
  have ht : Tendsto (fun r => c * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero hc).ge
  have hp := ht.eventually h.1
  refine ⟨hp.mono fun _ hr => mul_pos hA hr, ?_⟩
  have hlog := Real.tendsto_log_nhdsGT_zero
  have hlim := (hlog.const_div_atBot (Real.log A)).add
    ((h.2.comp ht).mul ((hlog.const_div_atBot (Real.log c)).add_const 1))
  rw [zero_add, zero_add, mul_one] at hlim
  apply hlim.congr'
  have hi := Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)
  filter_upwards [hp, hi, ht.eventually hi] with r hr hr₁ hr₂
  have h₁ := (Real.log_neg hr₁.1 hr₁.2).ne
  have h₂ : Real.log (c * r) ≠ 0 := (Real.log_neg hr₂.1 hr₂.2).ne
  simp only [Function.comp_apply, Real.log_mul hA.ne' hr.ne']
  field_simp
  rw [Real.log_mul hc.ne' hr₁.1.ne']
  ring

/-- Squeeze between two positive profiles of equal exponent. The inequalities
reverse after dividing the logarithms by `log r` for `r < 1`. -/
theorem HasExponent.squeeze (hu : HasExponent u d) (hw : HasExponent w d)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), u r ≤ v r ∧ v r ≤ w r) : HasExponent v d := by
  have hp := (hu.1.and h).mono fun _ hr => hr.1.trans_le hr.2.1
  refine ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' hw.2 hu.2 ?_ ?_⟩
  · filter_upwards [h, hp, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr hv hi
    exact div_le_div_of_nonpos_of_le (Real.log_neg hi.1 hi.2).le (Real.log_le_log hv hr.2)
  · filter_upwards [h, hu.1, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr hv hi
    exact div_le_div_of_nonpos_of_le (Real.log_neg hi.1 hi.2).le (Real.log_le_log hv hr.1)

/-- Two-sided comparison allows different constants on each side, both in the
mass and in the radius. The estimates need only hold for small positive radii. -/
theorem HasExponent.of_comparison (hu : HasExponent u d) {A B a b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), A * u (a * r) ≤ v r ∧ v r ≤ B * u (b * r)) :
    HasExponent v d :=
  (hu.rescale hA ha).squeeze (hu.rescale hB hb) h

/-- A pure change of radii, as occurs for nested families of balls. -/
theorem HasExponent.of_radii (hu : HasExponent u d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), u (a * r) ≤ v r ∧ v r ≤ u (b * r)) :
    HasExponent v d := by
  apply hu.of_comparison zero_lt_one zero_lt_one ha hb
  simpa only [one_mul] using h

/-- Compare extended masses before converting them to reals. The upper bound
is eventually finite by the positivity in `HasExponent`, even when the
underlying measure has infinite total mass. -/
theorem HasExponent.of_toReal_bounds {U V : ℝ → ℝ≥0∞}
    (hu : HasExponent (fun r => (U r).toReal) d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), U (a * r) ≤ V r ∧ V r ≤ U (b * r)) :
    HasExponent (fun r => (V r).toReal) d := by
  apply hu.of_radii ha hb
  have ht : Tendsto (fun r => b * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero hb).ge
  filter_upwards [h, ht.eventually hu.1] with r hr hp
  have hfin := (ENNReal.toReal_pos_iff.mp hp).2
  exact ⟨ENNReal.toReal_mono (hr.2.trans_lt hfin).ne hr.1, ENNReal.toReal_mono hfin.ne hr.2⟩

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y] {μ : Measure X} {x : X}

/-- The local dimension exists at `x` and equals `d`, using open metric balls. -/
abbrev HasLocalDimension (μ : Measure X) (x : X) (d : ℝ) : Prop :=
  HasExponent (fun r => μ.real (ball x r)) d

/-- Open and closed balls give the same exponent without any hypothesis about
the measure of spheres. This lets a closed-ball limit feed an open-ball estimate. -/
theorem hasLocalDimension_iff_closedBall :
    HasLocalDimension μ x d ↔ HasExponent (fun r => μ.real (closedBall x r)) d := by
  constructor
  · intro h
    apply h.of_toReal_bounds (U := fun r => μ (ball x r)) (V := fun r => μ (closedBall x r))
      zero_lt_one zero_lt_two
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [one_mul, two_mul]
    exact ⟨measure_mono ball_subset_closedBall,
      measure_mono (closedBall_subset_ball (lt_add_of_pos_right r hr))⟩
  · intro h
    apply h.of_toReal_bounds (U := fun r => μ (closedBall x r)) (V := fun r => μ (ball x r))
      (half_pos zero_lt_one) zero_lt_one
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [one_mul, div_mul_eq_mul_div, one_mul]
    exact ⟨measure_mono (closedBall_subset_ball (half_lt_self hr)),
      measure_mono ball_subset_closedBall⟩

/-- The corresponding closed-ball upper local dimension, expressed as a
`limsup` as in `ErgodicTheory.Multifractal.localDimension`. -/
theorem HasLocalDimension.limsup_closedBall (h : HasLocalDimension μ x d) :
    limsup (fun r => Real.log (μ.real (closedBall x r)) / Real.log r) (𝓝[>] 0) = d :=
  (hasLocalDimension_iff_closedBall.mp h).2.limsup_eq

/-- For a law carried by `t`, restriction to a relative neighbourhood in `t`
preserves local dimension. For example, `t` can be the atom of a conditional
law and `s` a local plaque inside that atom. -/
theorem HasLocalDimension.restrict_of_mem_nhdsWithin [OpensMeasurableSpace X] {s t : Set X}
    (h : HasLocalDimension μ x d) (ht : ∀ᵐ z ∂μ, z ∈ t) (hs : s ∈ 𝓝[t] x) :
    HasLocalDimension (μ.restrict s) x d := by
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  apply h.of_radii zero_lt_one zero_lt_one
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have heq : ball x r ∩ s =ᵐ[μ] ball x r := by
    filter_upwards [ht] with z hz
    exact ⟨fun hzs => hzs.1, fun hzr =>
      ⟨hzr, hsub ⟨hball (ball_subset_ball hr.2.le hzr), hz⟩⟩⟩
  rw [one_mul, measureReal_restrict_apply measurableSet_ball,
    measureReal_congr heq]
  exact ⟨le_rfl, le_rfl⟩

/-- Restriction to an ambient neighbourhood preserves local dimension. -/
theorem HasLocalDimension.restrict [OpensMeasurableSpace X] {s : Set X}
    (h : HasLocalDimension μ x d) (hs : s ∈ 𝓝 x) :
    HasLocalDimension (μ.restrict s) x d :=
  h.restrict_of_mem_nhdsWithin (t := univ) (Eventually.of_forall mem_univ)
    (mem_nhdsWithin_of_mem_nhds hs)

/-- Positive finite renormalization preserves local dimension. -/
theorem HasLocalDimension.smul {c : ℝ≥0} (h : HasLocalDimension μ x d) (hc : 0 < c) :
    HasLocalDimension (c • μ) x d := by
  unfold HasLocalDimension
  simpa only [one_mul, measureReal_nnreal_smul_apply] using
    h.rescale (NNReal.coe_pos.mpr hc) zero_lt_one

variable {f : X → Y}

/-- For a conditional law it suffices to control distortion relative to the
centre at almost every point sampled from that law. Neither injectivity nor
pointwise bounds away from its support are required. -/
theorem HasLocalDimension.map_of_ae_dist [OpensMeasurableSpace Y]
    (h : HasLocalDimension μ x d) (hf : AEMeasurable f μ)
    {L K : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hdist : ∀ᵐ z ∂μ, dist (f z) (f x) ≤ L * dist z x ∧
      dist z x ≤ K * dist (f z) (f x)) :
    HasLocalDimension (μ.map f) (f x) d := by
  apply h.of_toReal_bounds (U := fun r => μ (ball x r))
    (V := fun r => μ.map f (ball (f x) r)) (inv_pos.mpr hL) hK
  filter_upwards with r
  rw [Measure.map_apply_of_aemeasurable hf measurableSet_ball]
  constructor
  · apply measure_mono_ae
    filter_upwards [hdist] with z hz
    intro hzr
    exact mem_ball.mpr (hz.1.trans_lt ((lt_inv_mul_iff₀ hL).mp (mem_ball.mp hzr)))
  · apply measure_mono_ae
    filter_upwards [hdist] with z hz
    intro hzr
    exact mem_ball.mpr (hz.2.trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hzr) hK))

/-- A bi-Lipschitz embedding preserves local dimension at every point where
it exists, even if the image is a proper subset of the target. -/
theorem HasLocalDimension.map_of_bilipschitz
    [OpensMeasurableSpace X] [BorelSpace Y]
    (h : HasLocalDimension μ x d) {L K : ℝ≥0}
    (hl : LipschitzWith L f) (hk : AntilipschitzWith K f) :
    HasLocalDimension (μ.map f) (f x) d := by
  have hL := add_pos_of_nonneg_of_pos L.property zero_lt_one
  have hK := add_pos_of_nonneg_of_pos K.property zero_lt_one
  apply h.map_of_ae_dist hl.continuous.measurable.aemeasurable hL hK
  filter_upwards with z
  exact ⟨(hl.dist_le_mul z x).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) dist_nonneg),
    (hk.le_mul_dist z x).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) dist_nonneg)⟩

end SmoothDynamics.LocalDimension
