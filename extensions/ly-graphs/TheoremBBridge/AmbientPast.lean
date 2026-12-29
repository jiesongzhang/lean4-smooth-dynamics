import TheoremBBridge.AmbientTerminal

/-!
# A terminal label predicts any finite backward word at zero cost

The label determines the past of its finite refinement symbol. That
symbol has full entropy. Adding a second finite past therefore gives
only a subexponential likelihood loss.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

open ErgodicTheory.Entropy PartitionBridge ProbabilityTheory

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {T : X ≃ X} {μ : Measure X} [IsProbabilityMeasure μ] {A : Label X}
    {P : Block X} {h : ℝ}

private theorem past_rate_zero {p q u : ℕ → ℝ} {a b : ℝ}
    (hp : HasRate p a) (hq : HasRate q b) (hle : b ≤ a)
    (hl : ∀ᶠ n in atTop, p n ≤ q n * (((n : ℝ) + 1)^2 * u n))
    (hu : ∀ n, u n ≤ 1) : HasRate u 0 := by
  have hc : HasRate (fun n : ℕ => ((n : ℝ) + 1)^2) 0 := polynomial_loss_rate
  have hr := hp.div (hq.mul hc)
  rw [add_zero] at hr
  have hlo : ∀ᶠ n in atTop, p n / (q n * ((n : ℝ) + 1)^2) ≤ u n := by
    filter_upwards [hl,hq.1,hc.1] with n hn hq' hc'
    rw [div_le_iff₀' (mul_pos hq' hc'), mul_assoc]
    exact hn
  have hpos := (hr.1.and hlo).mono fun _ h => h.1.trans_le h.2
  have hh : HasRate (fun _ => (1 : ℝ)) 0 := hasRate_const zero_lt_one
  have hb : a - b ≤ 0 := by
    refine le_of_tendsto_of_tendsto hr.2 hh.2 ?_
    filter_upwards [hr.1,hlo] with n hn he
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn (he.trans (hu _))) (by positivity)
  rw [hb.antisymm (sub_nonneg.mpr hle)] at hr
  refine ⟨hpos, tendsto_of_tendsto_of_tendsto_of_le_of_le' hr.2 hh.2 ?_ ?_⟩
  · filter_upwards [hr.1,hlo] with n hn he
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn he) (by positivity)
  filter_upwards [hpos] with n hn
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hn (hu _)) (by positivity)

private theorem inverse_names (hP : RefinesBy T A P)
    (hi : Measurable T.symm) (n : ℕ) :
    let D := centeredWord hi (P.meas.comp hi) n
    D.space.comap D.read ≤ A.alg := by
  intro D
  refine Fast.algebra_le D.meas A.meas fun x y he => ?_
  have h (i : ℕ) : A.l (T.symm^[i] x) = A.l (T.symm^[i] y) := by
    induction i with
    | zero => exact he
    | succ i ih =>
      apply ((hP _ _).mp ?_).2
      rwa [Function.iterate_succ_apply', Function.iterate_succ_apply',
        T.apply_symm_apply, T.apply_symm_apply]
  funext j
  apply ((hP _ _).mp ?_).1
  rw [T.apply_symm_apply,T.apply_symm_apply]
  exact h _

theorem backward_rate (hP : RefinesBy T A P) (ho : ObservationData μ T A h)
    (he : (h : EReal) = ksEntropy μ T) (ht : Ergodic T μ) (hi : Ergodic T.symm μ)
    (Q : Block X) : ∀ᵐ x ∂μ, HasRate (fun n =>
      (centeredWord hi.measurable Q.meas n).mass A.l μ x) 0 := by
  let F : X ≃ᵐ X := ⟨T, ht.measurable, hi.measurable⟩
  let D := centeredWord hi.measurable (P.meas.comp hi.measurable)
  let B := centeredWord hi.measurable Q.meas
  let W := word hi.measurable (P.meas.comp ht.measurable)
  let R := centeredWord hi.measurable ((P.meas.comp hi.measurable).prodMk Q.meas)
  have hR := (centeredWord_rates hi ht.measurable
    ((P.meas.comp hi.measurable).prodMk Q.meas)).mono fun _ hx => hx.2
  have hW := (word_rates hi ht.measurable (P.meas.comp ht.measurable)).mono fun _ hx => hx.2
  have hle : pastEntropy μ hi.measurable ((P.meas.comp hi.measurable).prodMk Q.meas) ≤ h := by
    apply EReal.coe_le_coe_iff.mp
    rw [he, Terminal.pastEntropy_eq_partition hi.toMeasurePreserving ht.measurable _]
    exact (ksEntropyPartition_coe_le_ksEntropy hi.toMeasurePreserving _).trans_eq
      (ksEntropy_symm (T := F) ht.toMeasurePreserving)
  have hge : h ≤ pastEntropy μ hi.measurable (P.meas.comp ht.measurable) := by
    rw [Terminal.pastEntropy_eq_partition hi.toMeasurePreserving ht.measurable _]
    have hs : symbol μ ((P.meas.comp ht.measurable).comp hi.measurable) = symbol μ P.meas := by
      simp only [Function.comp_assoc, show (⇑T) ∘ T.symm = id from funext T.apply_symm_apply,
        Function.comp_id]
    rw [hs]
    refine le_trans ?_ (ksEntropyPartition_symm (T := F) ht.toMeasurePreserving _).ge
    rw [← IsLUB.unique (hP.oneStep ht.measurable) ho.step]
    apply PartialEntropy.condEntropy_le_ksEntropyPartition A.le ho.inc ht.toMeasurePreserving
    change generatedSigmaAlgebra μ (symbol μ P.meas) ≤ _
    rw [symbol_alg, hP.refinement ht.measurable]
    exact le_sup_left
  let t := fun _ : X => ()
  have hle' (n : ℕ) : (D n).info t ≤ A.alg := by
    rw [Block.info_eq, show MeasurableSpace.comap t inferInstance = ⊥ from
      MeasurableSpace.comap_const (), bot_sup_eq]
    exact inverse_names hP hi.measurable n
  have hl := ae_likelihood (μ := μ) (I := fun n => (B n).I) (p := fun n => (B n).read)
    (fun n i => (B n).meas (measurableSet_singleton i)) hle' (fun _ => A.le)
  filter_upwards [hR, hi.toMeasurePreserving.quasiMeasurePreserving.ae hW, hl,
    ae_all_iff.mpr fun n => Block.chain (μ := μ) (show Measurable t from measurable_const)
      (D n) (B n)] with x hx hz hh hchain
  refine past_rate_zero hx hz (neg_le_neg (hle.trans hge)) ?_
    (fun _ => measureReal_le_one)
  filter_upwards [hh] with n hn
  have hd : μ.real ((D n).cell x) ≤ μ.real ((W n).cell (T.symm x)) := by
    have hm : MeasurableSet ((W n).cell (T.symm x)) :=
      (W n).meas (measurableSet_singleton _)
    rw [measureReal_def, measureReal_def, ← hi.toMeasurePreserving.measure_preimage
      hm.nullMeasurableSet]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    refine measure_mono fun y hy => ?_
    funext j
    have h := congrFun hy j.castSucc
    change P.read (T.symm (T.symm^[j.val] y)) = P.read (T.symm (T.symm^[j.val] x)) at h
    change P.read (T (T.symm^[j.val+1] (T.symm y))) = P.read (T (T.symm^[j.val+1] (T.symm x)))
    rwa [Function.iterate_succ_apply', Function.iterate_succ_apply', T.apply_symm_apply,
      T.apply_symm_apply, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hj : μ.real ((R n).cell x) ≤ μ.real (((D n).pair (B n)).cell x) := by
    refine measureReal_mono fun y hy => Prod.ext ?_ ?_
    · exact funext fun j => congrArg Prod.fst (congrFun hy j)
    exact funext fun j => congrArg Prod.snd (congrFun hy j)
  have hv := hchain n
  have htμ : law μ t x = μ := trivial_law μ x
  simp only [Block.mass, htμ] at hv
  rw [hv] at hj
  exact hj.trans (mul_le_mul hd hn measureReal_nonneg measureReal_nonneg)

end InvariantGraphs.TwoSided.Counting
