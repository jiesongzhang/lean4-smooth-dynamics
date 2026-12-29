import TheoremBBridge.BallDilation

/-!
# A relative pointwise dimension comparison

The two balls now have exactly the same radius. The estimates compare
their logarithmic dimensions at each small scale, so they continue to
make sense when neither pointwise dimension exists.
-/

open MeasureTheory Filter Metric Set
open SmoothDynamics.LocalDimension
open InvariantGraphs.TwoSided.Counting
open scoped Topology ENNReal NNReal

namespace LedrappierYoung

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y]
    [MetricSpace X] [MeasurableSpace X]
    {ν : Measure Y} {μ : Measure X} {π : Y → X} {l u : ℝ}

/-- Difference between upstairs and downstairs logarithmic mass
quotients at matching radii. -/
noncomputable def relativeSlope (ν : Measure Y) (μ : Measure X) (π : Y → X) (y : Y) (r : ℝ) :=
  Real.log (ν.real (ball y r)) / Real.log r -
    Real.log (μ.real (ball (π y) r)) / Real.log r

def RelativePointwise (ν : Measure Y) (μ : Measure X) (π : Y → X) (l u : ℝ) : Prop :=
  ∀ᵐ y ∂ν,
    (∀ a < l, ∀ᶠ r in 𝓝[>] (0:ℝ), a ≤ relativeSlope ν μ π y r) ∧
    (∀ b > u, ∀ᶠ r in 𝓝[>] (0:ℝ), relativeSlope ν μ π y r ≤ b)

theorem RelativePointwise.limit (h : RelativePointwise ν μ π l l) :
    ∀ᵐ y ∂ν, Tendsto (relativeSlope ν μ π y) (𝓝[>] 0) (𝓝 l) := by
  filter_upwards [h] with y hy
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    exact (hy.1 b hb).mono fun _ h => hab.trans_le h
  · intro b hb
    obtain ⟨a,ha,hab⟩ := exists_between hb
    exact (hy.2 a ha).mono fun _ h => h.trans_lt hab

theorem RelativePointwise.of_limit (h : ∀ᵐ y ∂ν,
    Tendsto (relativeSlope ν μ π y) (𝓝[>] 0) (𝓝 l)) (hle : l ≤ u) :
    RelativePointwise ν μ π l u := by
  filter_upwards [h] with y hy
  exact ⟨fun _ ha => hy.eventually_const_le ha, fun _ hb => hy.eventually_le_const (hle.trans_lt hb)⟩

private theorem from_rationals
    (h : ∀ a < l, ∀ᵐ y ∂ν, ∀ᶠ r in 𝓝[>] (0:ℝ), a ≤ relativeSlope ν μ π y r)
    (g : ∀ b > u, ∀ᵐ y ∂ν, ∀ᶠ r in 𝓝[>] (0:ℝ), relativeSlope ν μ π y r ≤ b) :
    RelativePointwise ν μ π l u := by
  have h₁ (a : ℚ) : ∀ᵐ y ∂ν, (a:ℝ) < l →
      ∀ᶠ r in 𝓝[>] (0:ℝ), (a:ℝ) ≤ relativeSlope ν μ π y r := by
    by_cases ha : (a:ℝ) < l
    · exact (h a ha).mono fun _ h _ => h
    exact .of_forall fun _ h => (ha h).elim
  have h₂ (b : ℚ) : ∀ᵐ y ∂ν, u < (b:ℝ) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), relativeSlope ν μ π y r ≤ (b:ℝ) := by
    by_cases hb : u < (b:ℝ)
    · exact (g b hb).mono fun _ h _ => h
    exact .of_forall fun _ h => (hb h).elim
  filter_upwards [ae_all_iff.mpr h₁, ae_all_iff.mpr h₂] with y hy hy'
  constructor
  · intro a ha
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
    exact (hy q hq').mono fun _ h => hq.le.trans h
  · intro b hb
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hb
    exact (hy' q hq).mono fun _ h => h.trans hq'.le

variable [BorelSpace X] [CompactSpace X] [BorelSpace Y] [CompactSpace Y]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

omit [BorelSpace X] [CompactSpace X] in
private theorem support_pos {x : X} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (ball x r) :=
  ENNReal.toReal_pos ((Measure.mem_support_iff_forall x).mp hx _
    (ball_mem_nhds _ hr)).ne' (measure_ne_top _ _)

omit [BorelSpace Y] in
theorem RelativePointwise.of_scaled {m : ℕ} {f : X → Fin m → ℝ} {K J : ℝ≥0}
    (hp : MeasurePreserving π ν μ)
    (hl : LipschitzWith K f) (hj : AntilipschitzWith J f)
    (h : ∀ a < l, ∀ᵐ y ∂ν, ∃ c > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ν.real (ball y r) ≤ μ.real (ball (π y) (c*r)) * r ^ a)
    (g : ∀ b > u, ∀ᵐ y ∂ν, ∃ c > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ.real (ball (π y) (c*r)) * r ^ b ≤ ν.real (ball y r)) :
    RelativePointwise ν μ π l u := by
  apply from_rationals
  · intro a ha
    obtain ⟨e,he,he'⟩ := exists_between ha
    filter_upwards [h e he', hp.quasiMeasurePreserving.ae
      (ae_dilation (μ := μ) hl hj (sub_pos.mpr he)), Measure.support_mem_ae,
      hp.quasiMeasurePreserving.ae (Measure.support_mem_ae (μ := μ))] with y hy hx hy' hx'
    obtain ⟨c, _, hmass⟩ := hy
    filter_upwards [hmass, hx c 1 one_pos, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
      with r hr hd hr'
    rw [one_mul] at hd
    have hh := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hr'.1.le a)
    rw [mul_assoc, ← Real.rpow_add hr'.1, sub_add_cancel] at hh
    have ht := Real.log_le_log (support_pos hy' hr'.1) (hr.trans hh)
    rw [Real.log_mul (support_pos hx' hr'.1).ne' (Real.rpow_pos_of_pos hr'.1 a).ne',
      Real.log_rpow hr'.1] at ht
    rw [relativeSlope, ← sub_div, le_div_iff_of_neg (Real.log_neg hr'.1 hr'.2)]
    linarith only [ht]
  · intro b hb
    obtain ⟨e,he,he'⟩ := exists_between hb
    filter_upwards [g e he, hp.quasiMeasurePreserving.ae
      (ae_dilation (μ := μ) hl hj (sub_pos.mpr he')),
      hp.quasiMeasurePreserving.ae (Measure.support_mem_ae (μ := μ))] with y hy hx hx'
    obtain ⟨c, hc, hmass⟩ := hy
    filter_upwards [hmass, hx 1 c hc, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
      with r hr hd hr'
    rw [one_mul] at hd
    have hh := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hr'.1.le e)
    rw [mul_assoc, ← Real.rpow_add hr'.1, sub_add_cancel] at hh
    have hpos := Real.rpow_pos_of_pos hr'.1 b
    have ht := Real.log_le_log (mul_pos (support_pos hx' hr'.1) hpos) (hh.trans hr)
    rw [Real.log_mul (support_pos hx' hr'.1).ne' hpos.ne', Real.log_rpow hr'.1] at ht
    rw [relativeSlope, ← sub_div, div_le_iff_of_neg (Real.log_neg hr'.1 hr'.2)]
    linarith only [ht]

end LedrappierYoung
