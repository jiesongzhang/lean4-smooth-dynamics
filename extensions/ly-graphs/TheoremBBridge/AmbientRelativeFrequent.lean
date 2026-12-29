import TheoremBBridge.AmbientJoint

/-!
# Lower mass along a subsequence

The Hausdorff estimate only needs arbitrarily small radii. A positive
set downstairs with dimension below the requested exponent supplies
such radii. This avoids any packing dimension hypothesis.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

open SmoothDynamics.PesinBlocks

variable {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {T : X ≃ X} {μ : Measure X} [IsProbabilityMeasure μ] {K : ℝ≥0}
    {S : Set X} {χ C d a : ℝ}

private theorem small_shift {r : ℝ} (i k : ℕ) :
    scale r (i+k) = scale r i * scale r k := by
  simp only [scale,Nat.cast_add,add_mul,Real.exp_add]

theorem frequent_base (hχ : 0 < χ) (hd : dimH S < ENNReal.ofReal d) :
    ∀ᵐ x ∂μ, x ∈ S → ∃ᶠ n in atTop,
      scale (d * -χ) n ≤ μ.real (ball x (scale (-χ) n/4)) := by
  let A := {x | ∀ᶠ n in atTop, μ.real (ball x (scale (-χ) n/4)) < scale (d * -χ) n}
  obtain ⟨k,hk⟩ := (((scale_rate (-χ)).tendsto_zero
    (neg_lt_zero.mpr hχ)).eventually_le_const (half_pos zero_lt_one)).exists
  have hz : μ (S ∩ A) = 0 := by
    by_contra! h
    apply hd.not_ge
    refine le_trans ?_ (dimH_mono (inter_subset_left (s := S) (t := A)))
    apply le_dimH_of_upper_rate (pos_iff_ne_zero.mpr h) hχ
    refine ae_of_all _ fun x hx => ?_
    have hr := (scale_rate (d * -χ)).div (hasRate_const (scale_pos (d * -χ) k))
    rw [sub_zero] at hr
    refine ⟨_,hr,?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hx.2
    filter_upwards [eventually_ge_atTop (N+k)] with n hn
    obtain ⟨i,hni⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    rw [add_comm] at hni
    subst n
    refine (measureReal_mono (ball_subset_ball ?_)).trans ((hN i (by omega)).le.trans_eq ?_)
    · rw [small_shift]
      linarith only [mul_le_mul_of_nonneg_left hk (scale_pos (-χ) i).le]
    rw [small_shift, mul_div_cancel_right₀ _ (scale_pos _ _).ne']
  filter_upwards [ae_iff.mpr (show μ {x | ¬ x ∉ S ∩ A} = 0 by simpa using hz)] with x hx hxs
  intro h
  exact hx ⟨hxs,h.mono fun _ hn => lt_of_not_ge hn⟩

omit [CompactSpace X] in
theorem spread_frequent (ht : Ergodic T μ) (hi : LipschitzWith K T.symm)
    (hS : MeasurableSet S) (hs : 0 < μ S) (hc : 0 < C)
    (hm : ∀ᵐ x ∂μ, x ∈ S → ∃ᶠ n in atTop,
      scale (a * -χ) n ≤ μ.real (ball x (C * scale (-χ) n))) :
    ∀ᵐ x ∂μ, ∃ c > 0, ∃ᶠ n in atTop,
      scale (a * -χ) n ≤ μ.real (ball x (c * scale (-χ) n)) := by
  have hall := ae_all_iff.mpr fun m : ℕ =>
    (ht.toMeasurePreserving.iterate m).quasiMeasurePreserving.ae hm
  filter_upwards [ae_frequent_visits ht hS hs, hall] with x hx h
  obtain ⟨m, hm'⟩ := hx.exists
  let c := ((K : ℝ)^m + 1) * C
  refine ⟨c, by unfold c; positivity, ?_⟩
  refine (h m hm').mono ?_
  intro n hn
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

theorem measureDimH_le_frequent (hχ : 0 < χ)
    (h : ∀ a > d, ∀ᵐ x ∂μ, ∃ c > 0, ∃ᶠ n in atTop,
      scale (a * -χ) n ≤ μ.real (ball x (c * scale (-χ) n))) :
    measureDimH μ ≤ ENNReal.ofReal d := by
  refine le_of_forall_gt_imp_ge_of_dense (fun b hb => ?_)
  rcases eq_or_ne b ∞ with rfl | hbtop
  · exact le_top
  have hb' : d < b.toReal := lt_of_not_ge fun h' =>
    hb.not_ge ((ENNReal.ofReal_toReal hbtop).ge.trans (ENNReal.ofReal_le_ofReal h'))
  obtain ⟨a, hda, hab⟩ := exists_between hb'
  let A := {x | ∃ c > 0, ∃ᶠ n in atTop,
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
  obtain ⟨n, hn, hn', hn''⟩ := (hx.and_eventually (ht.and (hsmall.eventually_le_const hε))).exists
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


end InvariantGraphs.TwoSided.Counting
