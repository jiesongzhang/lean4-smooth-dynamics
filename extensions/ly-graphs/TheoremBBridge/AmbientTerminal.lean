import TheoremBBridge.AmbientLower
import TheoremBBridge.CrossWord

/-!
# Future words given a terminal plaque

A finite symbol realizes the entire one-step entropy of the plaque label.
Adjoin that symbol to any finite observation. The ordinary rate of the
larger word cannot exceed KS entropy, and its conditional information
cannot be smaller than the cost of the refining symbol. The likelihood
comparison then gives equality, which descends to the original observation.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting


open ErgodicTheory.Entropy PartitionBridge

variable {X : Type} [MeasurableSpace X] [MetricSpace X] [StandardBorelSpace X]
    {T : X ≃ X} {μ : Measure X} [IsProbabilityMeasure μ] {d : ℝ}

/-- A label with a finite refinement symbol, reaching the KS endpoint. -/
def TerminalCost (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ X) (d : ℝ) : Prop :=
  ∃ (L : Label X) (P : Block X) (h : ℝ), RefinesBy T L P ∧
    ObservationData μ T L h ∧ (h : EReal) = ksEntropy μ T ∧
    ∀ᵐ x ∂μ, HasLocalDimension (L.law μ x) x d

theorem TerminalCost.zero (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hz : ksEntropy μ T = 0) : TerminalCost μ T 0 := by
  let P : Block X := ⟨Unit, inferInstance, inferInstance, inferInstance,
    fun _ => (), measurable_const⟩
  exact ⟨Fast.points X, P, 0, points_refines _ _,
    singleton_observation (T := T) ht.toMeasurePreserving hi,
    EReal.coe_zero.trans hz.symm, points_dimension⟩

private theorem squeeze_info {p q u : ℕ → ℝ} {P Q : ℝ} (hp : HasRate p P)
    (hq : HasRate q Q) (hle : Q ≤ P)
    (hl : ∀ᶠ n in atTop, p n ≤ ((n : ℝ) + 1)^2 * u n)
    (hu : ∀ᶠ n in atTop, u n ≤ q n) : HasRate u P := by
  have hc : HasRate (fun n : ℕ => ((n : ℝ) + 1)^2) 0 := polynomial_loss_rate
  have hr := hp.div hc
  rw [sub_zero] at hr
  have ha := (hc.1.and hl).mono fun _ h => (div_le_iff₀' h.1).mpr h.2
  have hpos := (hr.1.and ha).mono fun _ h => h.1.trans_le h.2
  have hb : P ≤ Q := by
    refine le_of_tendsto_of_tendsto hr.2 hq.2 ?_
    filter_upwards [hr.1, ha, hu] with n hn h h'
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn (h.trans h')) (by positivity)
  rw [hle.antisymm hb] at hq
  refine ⟨hpos, tendsto_of_tendsto_of_tendsto_of_le_of_le' hr.2 hq.2 ?_ ?_⟩
  · filter_upwards [hr.1, ha] with n hn h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn h) (by positivity)
  · filter_upwards [hpos, hu] with n hn h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn h) (by positivity)

omit [MetricSpace X] in
theorem refined_rate {P : Block X} {L : Label X} {h : ℝ}
    (hp : RefinesBy T L P) (ho : ObservationData μ T L h)
    (he : (h : EReal) = ksEntropy μ T) (ht : Ergodic T μ) (hi : Measurable T.symm)
    (D : Block X) : ∀ᵐ x ∂μ, HasRate (fun n =>
      (centeredWord ht.measurable D.meas n).mass L.l μ x) (-pastEntropy μ ht.measurable D.meas) := by
  let R := D.pair P
  let B := centeredWord ht.measurable R.meas
  have hc (n : ℕ) : (centeredWord ht.measurable D.meas n).Coarser (B n) :=
    fun _ _ h => funext fun j => congrArg Prod.fst (congrFun h j)
  have hf (n : ℕ) : (names ht.measurable P n).Coarser (B n) :=
    fun _ _ h => funext fun j => congrArg Prod.snd (congrFun h j.castSucc)
  have hm := (centeredWord_rates ht hi R.meas).mono fun _ hx => hx.2
  refine condition L.meas hc hm ?_ ((centeredWord_rates ht hi D.meas).mono fun _ hx => hx.2)
  have hle : pastEntropy μ ht.measurable R.meas ≤ h := by
    apply EReal.coe_le_coe_iff.mp
    rw [he, Terminal.pastEntropy_eq_partition ht.toMeasurePreserving hi R.meas]
    exact ksEntropyPartition_coe_le_ksEntropy ht.toMeasurePreserving _
  have hw := hp.word_rate ht
  rw [IsLUB.unique (hp.oneStep ht.measurable) ho.step] at hw
  let t := fun _ : X => ()
  have htA : MeasurableSpace.comap t inferInstance ≤ L.alg := by
    rw [show MeasurableSpace.comap t inferInstance = ⊥ from MeasurableSpace.comap_const ()]
    exact bot_le
  have h₁ := ae_likelihood (μ := μ) (I := fun n => (B n).I) (p := fun n => (B n).read)
    (fun n i => (B n).meas (measurableSet_singleton i)) (fun _ => htA) (fun _ => L.le)
  filter_upwards [hw, hm, h₁] with x hx hy hz
  refine squeeze_info hy hx (neg_le_neg hle) ?_ (.of_forall fun n => measureReal_mono (fun _ hx => hf n hx))
  have htμ : law μ t x = μ := trivial_law μ x
  filter_upwards [hz] with n hn
  change (law μ t x).real ((B n).cell x) ≤ _ at hn
  rwa [htμ] at hn

end InvariantGraphs.TwoSided.Counting
