import TheoremBBridge.CountingExact

/-!
# Lower Hausdorff dimension from a ball estimate on a patch

The upper comparison sequence for the mass may depend on the point.
Only its exponential rate and the sequence of radii are prescribed.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Set X} {d χ : ℝ}

private theorem next_radius {v : ℕ → ℝ} (hχ : 0 < χ)
    (hv : HasRate v (d * -χ)) {a : ℝ} (ha : a < d) :
    ∀ᶠ n in atTop, v n ≤ (scale (-χ) (n+1) / 2) ^ a := by
  let C := Real.exp ((-χ - Real.log 2) * a)
  obtain ⟨b,hb,hb'⟩ := exists_between
    (mul_lt_mul_of_neg_right ha (neg_lt_zero.mpr hχ))
  filter_upwards [rate_le_scale hv hb, eventually_mul_scale_lt
    (inv_pos.mpr (show 0 < C from Real.exp_pos _)) hb'] with n hn he
  refine hn.trans ?_
  have hpos : 0 < C := Real.exp_pos _
  rw [inv_mul_lt_iff₀ hpos] at he
  refine he.le.trans_eq ?_
  unfold C
  rw [Real.rpow_def_of_pos (div_pos (scale_pos _ _) zero_lt_two),
    Real.log_div (scale_pos _ _).ne' two_ne_zero, scale, scale,
    Real.log_exp, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

/-- At a positive set of centres the ball mass has upper exponential
rate `-χd` or smaller. This is enough for a lower dimension bound. -/
theorem le_dimH_of_upper_rate (hs : 0 < μ S) (hχ : 0 < χ)
    (H : ∀ᵐ x ∂μ, x ∈ S → ∃ v : ℕ → ℝ, HasRate v (d * -χ) ∧
      ∀ᶠ n in atTop, μ.real (ball x (scale (-χ) n / 2)) ≤ v n) :
    ENNReal.ofReal d ≤ dimH S := by
  classical
  refine ENNReal.le_of_forall_nnreal_lt fun a ha => ?_
  rcases eq_or_ne a 0 with rfl | ha₀
  · simp
  have ha' : (a : ℝ) < d := by
    rw [← ENNReal.ofReal_coe_nnreal] at ha
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg a.coe_nonneg).mp ha
  let r (n : ℕ) := scale (-χ) n / 2
  have hr (n : ℕ) : 0 < r n := half_pos (scale_pos _ _)
  let U (k : ℕ) := ⋂ n ≥ k, {x | μ.real (ball x (r n)) ≤ (r (n+1)) ^ (a : ℝ)}
  have hm (k : ℕ) : MeasurableSet (U k) := by
    refine .iInter fun n => .iInter fun _ => measurableSet_le ?_ measurable_const
    exact (measurable_measure_prodMk_left (ν := μ)
      (show MeasurableSet {t : X × X | dist t.2 t.1 < r n} from
        measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)).ennreal_toReal
  have hc : ∀ᵐ x ∂μ, x ∈ S → ∃ k, x ∈ U k := by
    filter_upwards [H] with x hx hxs
    obtain ⟨v, hv, he⟩ := hx hxs
    obtain ⟨k, hk⟩ := eventually_atTop.1 (he.and (next_radius hχ hv ha'))
    exact ⟨k, mem_iInter₂.mpr fun n hn => (hk _ hn).1.trans (hk _ hn).2⟩
  obtain ⟨k, hk⟩ := positive_member hs U hc
  refine le_trans (le_dimH_of_uniform_ball_bound (pos_iff_ne_zero.mpr ha₀)
    (hm k) (half_pos (hr k)) ?_ inter_subset_right hk) (dimH_mono inter_subset_left)
  intro x hx t ht ht'
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa using ((scale_rate (-χ)).tendsto_zero (neg_lt_zero.mpr hχ)).div_const 2
  have h : ∃ n : ℕ, k < n ∧ r n ≤ t :=
    ((eventually_gt_atTop k).and (hlim.eventually_le_const ht)).exists
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find h ≠ 0 by have := (Nat.find_spec h).1; omega)
  have hf := Nat.find_spec h
  rw [hn] at hf
  have hkn : k ≤ n := Nat.le_of_lt_succ hf.1
  have hh : t < r n := by
    rcases hkn.eq_or_lt with rfl | hlt
    · exact ht'.trans_lt (half_lt_self (hr _))
    exact lt_of_not_ge fun hle => Nat.find_min h (show n < Nat.find h by omega) ⟨hlt, hle⟩
  exact (measureReal_mono (closedBall_subset_ball hh)).trans
    ((show μ.real (ball x (r n)) ≤ (r (n+1)) ^ (a : ℝ) from mem_iInter₂.mp hx n hkn).trans
      (Real.rpow_le_rpow (hr _).le hf.2 a.coe_nonneg))

end InvariantGraphs.TwoSided.Counting
