import TheoremBBridge.AmbientHausdorff

/-!
# All-scale pointwise estimates

Use closed metric balls in the logarithmic quotients, as in the library
definition of upper local dimension. Positivity at every radius and
eventual boundedness of the quotients are established explicitly.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting


open SmoothDynamics.GraphDimension

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {d e a b χ : ℝ} {x : X}

/-- The lower pointwise and upper pointwise dimensions lie in a fixed
interval at almost every centre. -/
def PointwiseBounds (μ : Measure X) (d e : ℝ) : Prop :=
  ∀ᵐ x ∂μ, (∀ r > 0, 0 < μ.real (closedBall x r)) ∧
    let q := fun r => Real.log (μ.real (closedBall x r)) / Real.log r
    (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) q ∧ (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) q ∧
      d ≤ liminf q (𝓝[>] 0) ∧ liminf q (𝓝[>] 0) ≤ localDimension μ x ∧
      localDimension μ x ≤ e

omit [CompactSpace X] [BorelSpace X] in
private theorem radius_pos (hx : x ∈ μ.support) (r : ℝ) (hr : 0 < r) :
    0 < μ.real (closedBall x r) :=
  ENNReal.toReal_pos ((Measure.mem_support_iff_forall x).mp hx _
    (closedBall_mem_nhds x hr)).ne' (measure_ne_top _ _)

/-- The lower Hausdorff dimension bound excludes a positive set of
centres with too large a mass at arbitrarily small scales. -/
theorem pointwise_lower (hd : ENNReal.ofReal d ≤ lowerHD μ) (ha : a < d) :
    ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      a ≤ Real.log (μ.real (closedBall x r)) / Real.log r := by
  rcases le_or_gt a 0 with h | h
  · refine ae_of_all _ fun x => ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact h.trans (div_nonneg_of_nonpos
        (Real.log_nonpos measureReal_nonneg measureReal_le_one)
        (Real.log_neg hr.1 hr.2).le)
  let A := {x | x ∈ μ.support ∧ ¬ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    a ≤ Real.log (μ.real (closedBall x r)) / Real.log r}
  have hA : dimH A ≤ ENNReal.ofReal a := by
    refine dimH_le_of_fine_cover_mass_lower (μ := μ) h.le ?_
    rintro x ⟨hx,hx'⟩ ε hε
    obtain ⟨r, hr, hr'⟩ := ((not_eventually.mp hx').and_eventually
      (Ioo_mem_nhdsGT (lt_min hε zero_lt_one))).exists
    obtain ⟨he,hr₁⟩ := lt_min_iff.mp hr'.2
    have he' := (div_lt_iff_of_neg (Real.log_neg hr'.1 hr₁)).mp (lt_of_not_ge hr)
    refine ⟨r, hr'.1, he.le, ?_⟩
    rw [Real.rpow_def_of_pos hr'.1, mul_comm]
    refine (ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le (radius_pos hx _ hr'.1)).mp
      he'.le)).trans ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hzero : μ A = 0 := by
    by_contra hn
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.le).mpr ha).not_ge
      (hd.trans ((lowerHD_le_dimH (pos_iff_ne_zero.mpr hn)).trans hA))
  have hh : ∀ᵐ x ∂μ, x ∉ A := by
    rw [ae_iff]
    simp only [not_not]
    exact hzero
  filter_upwards [Measure.support_mem_ae, hh] with x hx hx'
  exact of_not_not fun h' => hx' ⟨hx,h'⟩

omit [CompactSpace X] [BorelSpace X] in
/-- A geometric sequence of lower mass estimates implies a logarithmic
upper estimate at all sufficiently small positive radii. -/
theorem pointwise_upper (hχ : 0 < χ) (ha : a < b) (hb : 0 ≤ b) {c : ℝ} (hc : 0 < c)
    (hx : ∀ᶠ n in atTop, scale (a * -χ) n ≤ μ.real (ball x (c * scale (-χ) n))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log (μ.real (closedBall x r)) / Real.log r ≤ b := by
  classical
  let C := c * Real.exp χ
  have hC : 0 < C := mul_pos hc (Real.exp_pos _)
  have he := eventually_mul_scale_lt (Real.rpow_pos_of_pos hC b)
    (mul_lt_mul_of_neg_right ha (neg_lt_zero.mpr hχ))
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hx.and he)
  let s (n : ℕ) := c * scale (-χ) n
  have hs (n : ℕ) : 0 < s n := mul_pos hc (scale_pos _ _)
  have hl : Tendsto s atTop (𝓝 0) := by
    simpa only [s,mul_zero] using ((scale_rate (-χ)).tendsto_zero
      (neg_lt_zero.mpr hχ)).const_mul c
  filter_upwards [Ioo_mem_nhdsGT (lt_min (hs k) zero_lt_one)] with r hr
  have h : ∃ n : ℕ, k < n ∧ s n ≤ r :=
    ((eventually_gt_atTop k).and (hl.eventually_le_const hr.1)).exists
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find h ≠ 0 by have := (Nat.find_spec h).1; omega)
  have hf := Nat.find_spec h
  rw [hn] at hf
  have hkn : k ≤ n := Nat.le_of_lt_succ hf.1
  have hh : r < s n := by
    rcases hkn.eq_or_lt with rfl | hlt
    · exact (lt_min_iff.mp hr.2).1
    exact lt_of_not_ge fun hle => Nat.find_min h (show n < Nat.find h by omega) ⟨hlt, hle⟩
  have hr' : s n ^ b = C ^ b * scale (b * -χ) (n+1) := by
    have heq : s n = C * scale (-χ) (n+1) := by
      rw [show C = c * Real.exp χ from rfl, mul_assoc, scale, ← Real.exp_add,
        show s n = c * Real.exp (n * -χ) from rfl, Nat.cast_succ]
      congr 2
      ring
    rw [heq, Real.mul_rpow hC.le (scale_pos _ _).le,
      Real.rpow_def_of_pos (scale_pos _ _), scale, Real.log_exp, scale]
    congr 2
    ring
  obtain ⟨h₁, h₂⟩ := hk (n+1) (by omega)
  have hmass : r ^ b ≤ μ.real (closedBall x r) := by
    refine (Real.rpow_le_rpow hr.1.le hh.le hb).trans ?_
    rw [hr']
    exact h₂.le.trans (h₁.trans (measureReal_mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hf.2))))
  rw [div_le_iff_of_neg (Real.log_neg hr.1 (lt_min_iff.mp hr.2).2)]
  simpa only [Real.log_rpow hr.1] using Real.log_le_log (Real.rpow_pos_of_pos hr.1 b) hmass

/-- Pass from one exceptional set for each tolerance to simultaneous
bounds on both logarithmic limits. -/
theorem PointwiseBounds.of_estimate (hd : ENNReal.ofReal d ≤ lowerHD μ)
    (he : ∀ b > e, ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Real.log (μ.real (closedBall x r)) / Real.log r ≤ b) :
    PointwiseBounds μ d e := by
  obtain ⟨u, _, hu, hu'⟩ := exists_seq_strictMono_tendsto d
  obtain ⟨v, _, hv, hv'⟩ := exists_seq_strictAnti_tendsto e
  have hlo := ae_all_iff.mpr fun i => pointwise_lower hd (hu i)
  have hhi := ae_all_iff.mpr fun i => he (v i) (hv i)
  filter_upwards [Measure.support_mem_ae,hlo,hhi] with x hx h₁ h₂
  let q := fun r => Real.log (μ.real (closedBall x r)) / Real.log r
  have ha : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) q := ⟨u 0, h₁ 0⟩
  have hb : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) q := ⟨v 0, h₂ 0⟩
  refine ⟨radius_pos hx, ha, hb, ?_, liminf_le_limsup hb ha, ?_⟩
  · exact le_of_tendsto hu' (.of_forall fun i =>
      le_liminf_of_le hb.isCoboundedUnder_ge (h₁ i))
  exact ge_of_tendsto hv' (.of_forall fun i =>
    limsup_le_of_le ha.isCoboundedUnder_le (h₂ i))

theorem PointwiseBounds.of_exact (hd : ENNReal.ofReal d ≤ lowerHD μ)
    (h : ∀ᵐ x ∂μ, HasLocalDimension μ x d) : PointwiseBounds μ d d := by
  refine of_estimate hd fun b hb => ?_
  filter_upwards [h] with x hx
  have hc : HasExponent (fun r => μ.real (closedBall x r)) d := by
    refine HasExponent.of_radii hx zero_lt_one zero_lt_two ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [one_mul]
    exact ⟨measureReal_mono ball_subset_closedBall,
      measureReal_mono (closedBall_subset_ball (by linarith only [hr]))⟩
  exact (hc.2.eventually_lt_const hb).mono fun _ hr => hr.le

end InvariantGraphs.TwoSided.Counting
