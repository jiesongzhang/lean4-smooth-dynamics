import TheoremBBridge.AmbientVolume

/-!
# Hausdorff upper bound from a centre test

The patch supports lower mass estimates on a geometric sequence of
radii. Ergodicity carries the estimates to almost every point with a
point-dependent constant. A fine covering argument then gives the
upper Hausdorff dimension bound, even when the target is zero.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting


open SmoothDynamics.PesinBlocks

variable {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {T : X ≃ X} {μ : Measure X} [IsProbabilityMeasure μ] {m : ℕ} {K : ℝ≥0}
    {S : Set X} {P Q : Block X} {f : X → EuclideanSpace ℝ (Fin m)}
    {χ C d e a b : ℝ}

private theorem radius_power (χ : ℝ) (m : ℕ) :
    HasRate (fun n => scale (-χ) n ^ m) (m * -χ) := by
  refine (show (fun n => scale (-χ) n ^ m) = scale (m * -χ) from ?_) ▸ scale_rate _
  funext n
  rw [scale, scale, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Pointwise lower mass estimates on the patch, with an arbitrarily
small slack in the exponent. -/
theorem CenterTest.mass (H : CenterTest T S P Q f χ C)
    (hS : MeasurableSet S) (hf : Measurable f) (hb : ∀ x ∈ S, ‖f x‖ ≤ 4)
    (ht : Ergodic T μ) (hi : Ergodic T.symm μ) (hχ : 0 < χ)
    (hu : TerminalCost μ T d) (hs : TerminalCost μ T.symm e) (ha : d + e + m < a) :
    ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ n in atTop, scale (a * -χ) n ≤ μ.real (ball x (C * scale (-χ) n)) := by
  let η := (a - (d + e + m)) / 4
  have hη : 0 < η := div_pos (sub_pos.mpr ha) (by norm_num)
  let u := (d + η) * -χ
  let v := (e + η) * -χ
  have hu' : u < d * -χ :=
    mul_lt_mul_of_neg_right (lt_add_of_pos_right _ hη) (neg_lt_zero.mpr hχ)
  have hv' : v < e * -χ :=
    mul_lt_mul_of_neg_right (lt_add_of_pos_right _ hη) (neg_lt_zero.mpr hχ)
  obtain ⟨c, hc, hv⟩ := H.volume (μ := μ) hS hf hb ht.measurable hi.measurable hχ
  have hr := (((scale_rate u).mul (scale_rate v)).mul
    ((hasRate_const hc).mul (radius_power χ m))).div loss_rate
  have hl : a * -χ < u + v + (0 + m * -χ) - 0 := by
    rw [show u + v + (0 + m * -χ) - 0 = (d + e + m + 2 * η) * -χ by unfold u v; ring]
    apply mul_lt_mul_of_neg_right _ (neg_lt_zero.mpr hχ)
    unfold η
    linarith only [ha]
  filter_upwards [hu.seen ht hi.measurable P hS hχ hu', hs.seen hi ht.measurable Q hS hχ hv',
    hv] with x hx hy hz hxs
  filter_upwards [hx hxs, hy hxs, hz hxs, scale_le_of_rate hr hl] with n hn hn' hz' he
  have hpos := scale_pos (-χ) n
  apply he.trans
  refine (div_le_iff₀' (loss_pos n)).mpr (le_trans ?_ hz')
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hn hn' (scale_pos _ _).le measureReal_nonneg) (by positivity)

omit [CompactSpace X] in
theorem spread_mass (ht : Ergodic T μ) (hi : LipschitzWith K T.symm)
    (hS : MeasurableSet S) (hs : 0 < μ S) (hc : 0 < C)
    (hm : ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ n in atTop,
      scale (a * -χ) n ≤ μ.real (ball x (C * scale (-χ) n))) :
    ∀ᵐ x ∂μ, ∃ c > 0, ∀ᶠ n in atTop,
      scale (a * -χ) n ≤ μ.real (ball x (c * scale (-χ) n)) := by
  have hall := ae_all_iff.mpr fun m : ℕ =>
    (ht.toMeasurePreserving.iterate m).quasiMeasurePreserving.ae hm
  filter_upwards [ae_frequent_visits ht hS hs, hall] with x hx h
  obtain ⟨m, hm'⟩ := hx.exists
  let c := ((K : ℝ)^m + 1) * C
  refine ⟨c, by unfold c; positivity, ?_⟩
  filter_upwards [h m hm'] with n hn
  apply hn.trans
  have e := (ht.toMeasurePreserving.iterate m).measure_preimage
    (s := ball (T^[m] x) (C * scale (-χ) n)) measurableSet_ball.nullMeasurableSet
  rw [measureReal_def, ← e]
  refine measureReal_mono ?_
  intro y hy
  have hxy := (hi.iterate m).dist_le_mul_of_le (mem_ball.mp hy).le
  have hl : Function.LeftInverse T.symm T := T.symm_apply_apply
  rw [hl.iterate m y, hl.iterate m x, NNReal.coe_pow] at hxy
  change dist y x ≤ (K : ℝ)^m * (C * scale (-χ) n) at hxy
  apply mem_ball.mpr
  unfold c
  linarith only [hxy, mul_pos hc (scale_pos (-χ) n)]

theorem measureDimH_le_of_lower_mass (hχ : 0 < χ)
    (h : ∀ a > d, ∀ᵐ x ∂μ, ∃ c > 0, ∀ᶠ n in atTop,
      scale (a * -χ) n ≤ μ.real (ball x (c * scale (-χ) n))) :
    measureDimH μ ≤ ENNReal.ofReal d := by
  refine le_of_forall_gt_imp_ge_of_dense (fun b hb => ?_)
  rcases eq_or_ne b ∞ with rfl | hbtop
  · exact le_top
  have hb' : d < b.toReal := lt_of_not_ge fun h' =>
    hb.not_ge ((ENNReal.ofReal_toReal hbtop).ge.trans (ENNReal.ofReal_le_ofReal h'))
  obtain ⟨a, hda, hab⟩ := exists_between hb'
  let A := {x | ∃ c > 0, ∀ᶠ n in atTop,
    scale (a * -χ) n ≤ μ.real (ball x (c * scale (-χ) n))}
  have hA : μ Aᶜ = 0 := ae_iff.mp (h a hda)
  refine (show measureDimH μ ≤ dimH A from iInf₂_le A hA).trans ?_
  conv_rhs => rw [← ENNReal.ofReal_toReal hbtop]
  refine dimH_le_of_fine_cover_mass_lower (μ := μ) ENNReal.toReal_nonneg ?_
  rintro x ⟨c, hc, hx⟩ ε hε
  have hsmall : Tendsto (fun n => c * scale (-χ) n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((scale_rate (-χ)).tendsto_zero
      (neg_lt_zero.mpr hχ)).const_mul c
  have ht := eventually_mul_scale_lt (Real.rpow_pos_of_pos hc b.toReal)
    (mul_lt_mul_of_neg_right hab (neg_lt_zero.mpr hχ))
  obtain ⟨n, hn, hn', hn''⟩ := (hx.and (ht.and (hsmall.eventually_le_const hε))).exists
  refine ⟨_, mul_pos hc (scale_pos _ n), hn'', ?_⟩
  have hr : (c * scale (-χ) n) ^ b.toReal = c ^ b.toReal * scale (b.toReal * -χ) n := by
    rw [Real.mul_rpow hc.le (scale_pos _ _).le, Real.rpow_def_of_pos (scale_pos _ _),
      scale, Real.log_exp, scale]
    congr 2
    ring
  rw [hr]
  refine (ENNReal.ofReal_le_ofReal (hn'.le.trans hn)).trans ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact measure_mono ball_subset_closedBall

theorem CenterTest.upper (H : CenterTest T S P Q f χ C)
    (hS : MeasurableSet S) (hpos : 0 < μ S) (hf : Measurable f) (hb : ∀ x ∈ S, ‖f x‖ ≤ 4)
    (ht : Ergodic T μ) (hi : Ergodic T.symm μ) (hK : LipschitzWith K T.symm)
    (hχ : 0 < χ) (hC : 0 < C) (hu : TerminalCost μ T d) (hs : TerminalCost μ T.symm e) :
    measureDimH μ ≤ ENNReal.ofReal (d + e + m) :=
  measureDimH_le_of_lower_mass hχ fun _ ha =>
    spread_mass ht hK hS hpos hC (H.mass hS hf hb ht hi hχ hu hs ha)

end InvariantGraphs.TwoSided.Counting
