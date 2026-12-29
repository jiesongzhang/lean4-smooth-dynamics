import TheoremBBridge.AmbientTerminal

/-!
# One-sided lower mass bound for the observed sets

Only the covering half of incidence is needed. No assertion that the
opposite word is determined by the plaque label is made.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting


open SmoothDynamics.EntropyDimension

variable {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {T : X ≃ X} {μ : Measure X} [IsProbabilityMeasure μ] {d χ b : ℝ} {S : Set X}

theorem scale_le_of_rate {p : ℕ → ℝ} {a : ℝ} (hp : HasRate p a) (h : b < a) :
    ∀ᶠ n in atTop, scale b n ≤ p n := by
  filter_upwards [hp.1, hp.tendsto_log_div.eventually_const_lt h,
    eventually_gt_atTop 0] with n hn ht hn'
  exact (Real.le_log_iff_exp_le hn).mp ((lt_div_iff₀' (Nat.cast_pos.mpr hn')).mp ht).le

/-- The ordinary mass of all forward words seen on the patch near a
typical centre is large enough at every requested exponential rate. -/
theorem TerminalCost.seen (H : TerminalCost μ T d)
    (ht : Ergodic T μ) (hi : Measurable T.symm) (P : Block X)
    (hS : MeasurableSet S) (hχ : 0 < χ) (hb : b < d * -χ) :
    ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ n in atTop,
      scale b n ≤ μ.real (seen S (centeredWord ht.measurable P.meas n) (scale (-χ) n) x) := by
  obtain ⟨A, C, h, hc, ho, he, hd⟩ := H
  have hp := (refined_rate hc ho he ht hi P).and
    ((centeredWord_rates ht hi P.meas).mono fun _ hx => hx.2)
  let B := centeredWord ht.measurable P.meas
  let r := scale (-χ)
  let R n := Counting.seen S (B n) (r n)
  have hm (n : ℕ) : Measurable fun x => μ.real (R n x) :=
    (measurable_measure_prodMk_left (ν := μ) (seen_joint S (B n) (r n))).ennreal_toReal
  let E := {x | x ∈ S → ∀ᶠ n in atTop, scale b n ≤ μ.real (R n x)}
  have hE : MeasurableSet E := by
    rw [show E = Sᶜ ∪ ⋃ k : ℕ, ⋂ n ≥ k, {x | scale b n ≤ μ.real (R n x)} by
      ext; simp only [E, mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion, mem_iInter,
        eventually_atTop, imp_iff_not_or]]
    exact hS.compl.union (.iUnion fun _ => .iInter fun n => .iInter fun _ =>
      measurableSet_le measurable_const (hm n))
  rw [ae_iff]
  change μ Eᶜ = 0
  rw [← (A.disintegration μ).total _ hE.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_ae_condExpKernel A.le hp, ae_ae_condExpKernel A.le hd,
    ae_same_label (μ := μ) A.meas] with x hpx hdx hx
  let σ := law μ A.l x
  let D := S ∩ {z | A.l z = A.l x}
  have HI : Incidence D (fun n => (B n).read) (fun n => (B n).read) R r
      (fun _ => diam (univ : Set X) + 1) :=
    ⟨hS.inter (A.meas (measurableSet_singleton _)), fun n => (B n).meas,
      fun n => (B n).meas, fun n => seen_joint _ _ _,
      .of_forall fun _ _ _ u hu hdist _ he => ⟨u, hu.1, hdist, he⟩,
      .of_forall fun _ _ _ _ _ _ _ _ => lt_add_of_le_of_pos
        (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) zero_lt_one⟩
  refine ae_iff.mp (show ∀ᵐ z ∂σ, z ∈ E from ?_)
  filter_upwards [hpx, hdx, hx, HI.lower (σ := σ) (τ := μ)] with z hz hzd he' hl
  intro hzs
  have hq := hz.1
  unfold Block.mass at hq
  rw [law_eq_of_label_eq (μ := μ) he'] at hq
  rw [A.constant μ z x he'] at hzd
  have hw : HasRate (fun n => ratio σ μ (B n).read (B n).read z) 0 := by
    have hw' := hz.2.div hq
    rw [sub_self] at hw'
    exact hw'
  have hr : HasRate (fun n => r n / 2) (-χ) := by
    simpa only [sub_zero] using (scale_rate (-χ)).div (hasRate_const (zero_lt_two : (0 : ℝ) < 2))
  have hlo := (hw.mul (HasExponent.hasRate hzd hχ hr)).div loss_rate
  rw [zero_add, sub_zero] at hlo
  filter_upwards [scale_le_of_rate hlo hb, hl ⟨hzs,he'⟩, loss_rate.1] with n hn hs hp'
  exact hn.trans ((div_le_iff₀' hp').mpr hs)

end InvariantGraphs.TwoSided.Counting
