module

public import SmoothDynamics.ConditionalTower
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Conditional information for finite observations

Disintegrate the pointwise information along the conditioning label.
A single conditional law is constant along its own samples almost surely,
so the inner integral is a finite sum. Working first with nonnegative
integrals also proves integrability without any uniform positivity bound.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open scoped ENNReal

namespace InvariantGraphs

variable {X Y ι : Type*} [MeasurableSpace X] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {c : X → ι}

/-- The expectation of the information of a finite label under one law. -/
theorem lintegral_finite_information (ν : Measure X) [IsProbabilityMeasure ν]
    (hc : Measurable c) :
    (∫⁻ x, ENNReal.ofReal (-Real.log (ν.real {y | c y = c x})) ∂ν) =
      ENNReal.ofReal (∑ i, Real.negMulLog (ν.real {y | c y = i})) := by
  classical
  let A (i : ι) := {y | c y = i}
  let w (i : ι) := ENNReal.ofReal (-Real.log (ν.real (A i)))
  have hA (i : ι) : MeasurableSet (A i) := hc (measurableSet_singleton i)
  have he (x : X) : w (c x) = ∑ i, (A i).indicator (fun _ => w i) x := by
    simp [A, indicator, eq_comm]
  change (∫⁻ x, w (c x) ∂ν) = ENNReal.ofReal (∑ i, Real.negMulLog (ν.real (A i)))
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hA i)),
    ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Real.negMulLog
  rw [lintegral_indicator_const (hA i), neg_mul, ← mul_neg,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]

variable [StandardBorelSpace X] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {a : X → Y} (μ : Measure X) [IsProbabilityMeasure μ]

private theorem finite_shannon_aux (ha : Measurable a) (hc : Measurable c) :
    Integrable (fun x => -Real.log ((law μ a x).real {y | c y = c x})) μ ∧
    (∫ x, -Real.log ((law μ a x).real {y | c y = c x}) ∂μ) =
      ∫ x, (∑ i, Real.negMulLog ((law μ a x).real {y | c y = i})) ∂μ := by
  let p (x : X) (i : ι) := (law μ a x).real {y | c y = i}
  let I (x : X) := -Real.log (p x (c x))
  let H (x : X) := ∑ i, Real.negMulLog (p x i)
  have hp (i : ι) : Measurable fun x => p x i :=
    ((measurable_condExpKernel (μ := μ) (m := mY.comap a)
      (hc (measurableSet_singleton i))).mono ha.comap_le le_rfl).ennreal_toReal
  have hm : Measurable (fun z : X × ι => p z.1 z.2) :=
    measurable_from_prod_countable_left hp
  have hI : Measurable I := (hm.comp (measurable_id.prodMk hc)).log.neg
  have hH : Measurable H := Finset.measurable_sum _ fun i _ =>
    Real.continuous_negMulLog.measurable.comp (hp i)
  have hI₀ : 0 ≤ᵐ[μ] I := ae_of_all _ fun _ =>
    neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  have hH₀ (x : X) : 0 ≤ H x := Finset.sum_nonneg fun _ _ =>
    Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have hH' : Integrable H μ := by
    apply Integrable.of_bound hH.aestronglyMeasurable (∑ _i : ι, (1 : ℝ))
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (hH₀ x)]
    exact Finset.sum_le_sum fun _ _ =>
      (Real.negMulLog_le_one_sub_self measureReal_nonneg).trans
        (sub_le_self _ measureReal_nonneg)
  have he : (∫⁻ x, ENNReal.ofReal (I x) ∂μ) = ∫⁻ x, ENNReal.ofReal (H x) ∂μ := by
    let κ := condExpKernel μ (mY.comap a)
    have hcomp : (μ.trim ha.comap_le).bind κ = μ := condExpKernel_comp_trim ha.comap_le
    calc
      _ = ∫⁻ x, ENNReal.ofReal (I x) ∂(μ.trim ha.comap_le).bind κ := by rw [hcomp]
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (I y) ∂κ x ∂μ.trim ha.comap_le :=
        Measure.lintegral_bind κ.aemeasurable hI.ennreal_ofReal.aemeasurable
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (I y) ∂κ x ∂μ :=
        lintegral_trim ha.comap_le (hI.ennreal_ofReal.lintegral_kernel (κ := κ))
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_same_label (μ := μ) ha] with x hx
        refine Eq.trans ?_ (lintegral_finite_information (law μ a x) hc)
        apply lintegral_congr_ae
        filter_upwards [hx] with y hy
        simp only [I, p, law_eq_of_label_eq (μ := μ) hy]
  refine ⟨⟨hI.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hI₀).mpr ?_⟩, ?_⟩
  · rw [he]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hH₀)).mp hH'.2
  · rw [integral_eq_lintegral_of_nonneg_ae hI₀ hI.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hH₀) hH.aestronglyMeasurable, he]

/-- Pointwise conditional information of a finite label is integrable. -/
theorem finite_shannon_integrable (ha : Measurable a) (hc : Measurable c) :
    Integrable (fun x => -Real.log ((law μ a x).real {y | c y = c x})) μ :=
  (finite_shannon_aux μ ha hc).1

/-- The expected information of the observed symbol equals the expected
Shannon entropy of the conditional distribution of all symbols. -/
theorem finite_shannon (ha : Measurable a) (hc : Measurable c) :
    (∫ x, -Real.log ((law μ a x).real {y | c y = c x}) ∂μ) =
      ∫ x, (∑ i, Real.negMulLog ((law μ a x).real {y | c y = i})) ∂μ :=
  (finite_shannon_aux μ ha hc).2

end InvariantGraphs
