import TheoremBBridge.WordRate
import TheoremBBridge.BlockProduct
import ConditionalDimension
import ErgodicTheory.Entropy.AbramovRokhlin

/-!
# Ambient dimension of a two-sided shift

For every ergodic probability on the two-sided full shift with the dyadic
prefix metric, a pair of centered words describes an ambient ball up to a
factor of two in its radius. The argument uses no independence of symbols.
-/

open MeasureTheory Set Filter Metric ErgodicTheory.Entropy
open scoped ENNReal
open SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport
open SmoothDynamics.LocalDimension SmoothDynamics.EntropyDimension
open LedrappierYoung InvariantGraphs.PartitionBridge

namespace InvariantGraphs.ShiftModel

attribute [local instance] PiNat.metricSpace

variable {A : Type}

private def present (x : Space A) : A := x.1 0

private theorem forward (x : Space A) (i : ℕ) :
    present ((shift A)^[i] x) = x.1 i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

private theorem backward (x : Space A) (i : ℕ) :
    present ((shift A).symm^[i+1] x) = x.2 i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

variable [Fintype A] [MeasurableSpace A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] {μ : Measure (Space A)} [IsProbabilityMeasure μ]

/-- Exact local and Hausdorff dimensions in the dyadic metric on both
streams of the shift, including ergodic probabilities of zero entropy. -/
theorem shift_exact (ht : Ergodic (shift A) μ) :
    ∃ h : ℝ, (h : EReal) = ksEntropy μ (shift A) ∧
      InvariantGraphs.LedrappierYoung.Exact μ (2 * h / Real.log 2) := by
  have hi := GeometricBound.inverse_measurable ht.measurable
  let e : Space A ≃ᵐ Space A := ⟨shift A, ht.measurable, hi⟩
  have hr : Ergodic (shift A).symm μ := Ergodic.symm (e := e) ht
  have hp : Measurable (present (A := A)) := (measurable_pi_apply 0).comp measurable_fst
  let h := pastEntropy μ ht.measurable hp
  have hf : (h : EReal) = ksEntropy μ (shift A) := by
    apply Terminal.terminal_of_injOn ht.toMeasurePreserving hi hp MeasurableSet.univ
      (ae_of_all _ fun _ => mem_univ _)
    intro x _ y _ he
    apply Prod.ext
    · funext i
      rw [← forward, ← forward]
      exact congrFun (congrFun he i) 0
    · funext i
      rw [← backward, ← backward]
      exact congrFun (congrFun he 0) (i+1)
  have hb : pastEntropy μ hr.measurable hp = h := by
    apply EReal.coe_eq_coe_iff.mp
    rw [hf]
    refine Eq.trans ?_ (TwoSided.ksEntropy_symm (T := e) ht.toMeasurePreserving)
    apply Terminal.terminal_of_injOn hr.toMeasurePreserving ht.measurable hp MeasurableSet.univ
      (ae_of_all _ fun _ => mem_univ _)
    intro x _ y _ he
    apply Prod.ext
    · funext i
      rw [← forward, ← forward]
      exact congrFun (congrFun he 0) i
    · funext i
      rw [← backward, ← backward]
      exact congrFun (congrFun he (i+1)) 0
  let U := centeredWord ht.measurable hp
  let V := centeredWord hr.measurable hp
  have hu := centeredWord_rates ht hi hp
  have hv := centeredWord_rates hr ht.measurable hp
  have hm := TwoSided.pair_rate (P := U) (Q := V) (U := U) (V := V)
    (measurable_past hi hp) (measurable_past ht.measurable hp (T := (shift A).symm))
    (fun _ _ _ h => h) (fun _ _ _ h => h) (centeredWord_le_future ht.measurable hp)
    (hu.mono fun _ hx => hx.2) (hu.mono fun _ hx => hx.1)
    (hv.mono fun _ hx => hx.2) (hv.mono fun _ hx => hx.1)
    (hu.mono fun _ hx => hx.1) (hv.mono fun _ hx => hx.1)
  rw [hb, show -pastEntropy μ ht.measurable hp + -h = -(2*h) by unfold h; ring] at hm
  have hd : ∀ᵐ x ∂μ, HasLocalDimension μ x (2 * h / Real.log 2) := by
    have hr₀ : HasRate (fun n : ℕ => (1/2 : ℝ)^n) (-Real.log 2) := by
      simpa only [one_div, Real.log_inv] using SingleRate.pow_rate (show (0:ℝ) < 1/2 by norm_num)
    have hs := (hasRate_const (zero_lt_two : (0:ℝ) < 2)).mul hr₀
    rw [zero_add] at hs
    filter_upwards [hm] with x hx
    apply localDimension_of_sets (D := fun n => ((U n).pair (V n)).cell x)
      (Real.log_pos (by norm_num)) hr₀ hs hx
    · refine Eventually.of_forall fun n y hy => ?_
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hy
      rw [Block.pair_cell]
      constructor
      · funext j
        change present ((shift A)^[j.val] y) = present ((shift A)^[j.val] x)
        rw [forward, forward]
        exact PiNat.apply_eq_of_dist_lt hy.1 (Nat.le_of_lt_succ j.isLt)
      · funext j
        change present ((shift A).symm^[j.val] y) = present ((shift A).symm^[j.val] x)
        cases j using Fin.cases with
        | zero => exact PiNat.apply_eq_of_dist_lt hy.1 (Nat.zero_le n)
        | succ j =>
          rw [Fin.val_succ, backward, backward]
          exact PiNat.apply_eq_of_dist_lt hy.2 j.isLt.le
    · refine Eventually.of_forall fun n y hy => ?_
      rw [Block.pair_cell] at hy
      rw [mem_ball, Prod.dist_eq]
      refine lt_of_le_of_lt (b := (1/2 : ℝ)^n) (max_le ?_ ?_) (by
        exact lt_mul_of_one_lt_left (by positivity) one_lt_two)
      · apply PiNat.mem_cylinder_iff_dist_le.mp
        apply PiNat.mem_cylinder_iff.mpr
        intro i hi
        rw [← forward, ← forward]
        exact congrFun hy.1 ⟨i, Nat.lt_succ_of_lt hi⟩
      · apply PiNat.mem_cylinder_iff_dist_le.mp
        apply PiNat.mem_cylinder_iff.mpr
        intro i hi
        rw [← backward, ← backward]
        exact congrFun hy.2 ⟨i+1, Nat.succ_lt_succ hi⟩
  exact ⟨h, hf, hd, SmoothDynamicsErgodic.dimensions_of_exact hd⟩


open ErgodicTheory.Multifractal

variable {B : Type} [Fintype B] [MeasurableSpace B] [TopologicalSpace B]
    [DiscreteTopology B] [BorelSpace B] {m : Measure (Space B)} [IsProbabilityMeasure m]
    {π : Space A → Space B}

/-- The exact factor formula in the dyadic model for any measurable
factor of two shifts. Both signs have one rate, so each contributes
the relative entropy divided by log 2. -/
theorem shift_factor_exact (ht : Ergodic (shift A) μ)
    (hp : MeasurePreserving π μ m) (h : Function.Semiconj π (shift A) (shift B)) :
    ∃ H h₀ : ℝ, (H : EReal) = ksEntropy μ (shift A) ∧ (h₀ : EReal) = ksEntropy m (shift B) ∧
      h₀ ≤ H ∧ InvariantGraphs.LedrappierYoung.Exact μ (2 * H / Real.log 2) ∧
      InvariantGraphs.LedrappierYoung.Exact m (2 * h₀ / Real.log 2) ∧
      measureDimH μ = measureDimH m + ENNReal.ofReal (2 * (H - h₀) / Real.log 2) ∧
      (measureDimH μ = measureDimH m ↔ H = h₀) := by
  have hl : LipschitzWith 2 (shift B) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    push_cast
    linarith [shift_forward x y]
  have hf := hp.ergodic_of_ergodic_semiconj ht hl.continuous.measurable h
  obtain ⟨H, hH, ex⟩ := shift_exact ht
  obtain ⟨h₀, he, ex'⟩ := shift_exact hf
  have hle : h₀ ≤ H := by
    rw [← EReal.coe_le_coe_iff, hH, he]
    exact ksEntropy_le_of_isFactorMap ⟨hp, hf.measurable, h.comp_eq⟩
      ht.toMeasurePreserving hf.toMeasurePreserving
  have hpos : 0 ≤ h₀ := EReal.coe_nonneg.mp (he.symm ▸ ksEntropy_nonneg hf.toMeasurePreserving)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff : 0 ≤ H - h₀ := sub_nonneg.mpr hle
  have hfml : measureDimH μ = measureDimH m + ENNReal.ofReal (2 * (H - h₀) / Real.log 2) := by
    rw [ex.2.1, ex'.2.1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨H, h₀, hH, he, hle, ex, ex', hfml, ⟨fun hdim => ?_, fun heq => ?_⟩⟩
  · refine le_antisymm (le_of_not_gt fun hlt => ?_) hle
    have hfin : measureDimH m ≠ ∞ := ex'.2.1.trans_ne ENNReal.ofReal_ne_top
    have hlt' := ENNReal.lt_add_right hfin
      (ENNReal.ofReal_pos.mpr (div_pos (mul_pos zero_lt_two (sub_pos.mpr hlt)) hl2)).ne'
    exact hlt'.ne (hdim.symm.trans hfml)
  · rw [ex.2.1, ex'.2.1, heq]

end InvariantGraphs.ShiftModel
