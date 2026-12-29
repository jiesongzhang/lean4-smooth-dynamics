module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Transferring a mean across a measurable coboundary

At each real level the mass crossing upwards equals the mass crossing
downwards, by invariance of the measure. Integrating over the levels
shows that both parts of the coboundary have the same extended integral.
It suffices to bound one part, even when the transfer function itself
has no finite first moment.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace InvariantGraphs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → X}
    {u v w : X → ℝ}

private theorem lintegral_upcrossings [SFinite μ] {p q : X → ℝ}
    (hp : Measurable p) (hq : Measurable q) :
    (∫⁻ x, ENNReal.ofReal (q x - p x) ∂μ) =
      ∫⁻ t : ℝ, μ ((p ⁻¹' Iic t) \ (q ⁻¹' Iic t)) := by
  let k (x : X) (t : ℝ) : ℝ≥0∞ := (Ico (p x) (q x)).indicator 1 t
  have hk : Measurable (Function.uncurry k) := by
    have hs : MeasurableSet {z : X × ℝ | p z.1 ≤ z.2 ∧ z.2 < q z.1} :=
      (measurableSet_le (hp.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (hq.comp measurable_fst))
    exact measurable_one.indicator hs
  calc
    _ = ∫⁻ x, ∫⁻ t, k x t ∂volume ∂μ := by
      refine lintegral_congr fun x => ?_
      unfold k
      rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
    _ = ∫⁻ t, ∫⁻ x, k x t ∂μ ∂volume := lintegral_lintegral_swap hk.aemeasurable
    _ = _ := by
      refine lintegral_congr fun t => ?_
      have he : (fun x => k x t) = ((p ⁻¹' Iic t) \ (q ⁻¹' Iic t)).indicator 1 := by
        funext x
        simp only [k, indicator, mem_Ico, Set.mem_sdiff, mem_preimage, mem_Iic, not_le, Pi.one_apply]
      rw [he, lintegral_indicator_one (MeasurableSet.diff (hp measurableSet_Iic) (hq measurableSet_Iic))]

/-- The positive and negative parts of a measurable coboundary have
equal extended integrals, possibly infinite. -/
theorem coboundary_balance [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hw : Measurable w) :
    (∫⁻ x, ENNReal.ofReal (w (f x) - w x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (w x - w (f x)) ∂μ := by
  refine (lintegral_upcrossings hw (hw.comp hf.measurable)).trans
    (Eq.trans ?_ (lintegral_upcrossings (hw.comp hf.measurable) hw).symm)
  refine lintegral_congr fun t => ?_
  let s := w ⁻¹' Iic t
  have hs : MeasurableSet s := hw measurableSet_Iic
  change μ (s \ f ⁻¹' s) = μ ((f ⁻¹' s) \ s)
  rw [measure_sdiff' _ (hf.measurable hs).nullMeasurableSet (measure_ne_top μ _),
    measure_sdiff' _ hs.nullMeasurableSet (measure_ne_top μ _),
    hf.measure_preimage hs.nullMeasurableSet, union_comm]

/-- A nonnegative observation differing from an integrable one by a
measurable coboundary is integrable with the same mean. -/
theorem mean_transfer [IsProbabilityMeasure μ] (hf : MeasurePreserving f μ μ)
    (hu : Integrable u μ) (hv : Measurable v) (hw : Measurable w)
    (hp : ∀ᵐ x ∂μ, 0 ≤ v x)
    (he : ∀ᵐ x ∂μ, v x - u x = w (f x) - w x) :
    Integrable v μ ∧ (∫ x, v x ∂μ) = ∫ x, u x ∂μ := by
  have hbal : (∫⁻ x, ENNReal.ofReal (v x - u x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (-(v x - u x)) ∂μ := by
    refine Eq.trans (lintegral_congr_ae ?_) ((coboundary_balance hf hw).trans ?_)
    · filter_upwards [he] with x hx using congrArg ENNReal.ofReal hx
    · apply lintegral_congr_ae
      filter_upwards [he] with x hx
      rw [hx, neg_sub]
  have hfin : (∫⁻ x, ENNReal.ofReal (u x) ∂μ) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono ?_) hu.hasFiniteIntegral
    intro x
    change ENNReal.ofReal (u x) ≤ ‖u x‖ₑ
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hi : Integrable v μ := by
    refine ⟨hv.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (v x - u x) + ENNReal.ofReal (u x) ∂μ := by
        refine lintegral_mono fun x => ?_
        exact (congrArg ENNReal.ofReal (sub_add_cancel (v x) (u x)).symm).trans_le
          ENNReal.ofReal_add_le
      _ = _ := lintegral_add_right' _ hu.aemeasurable.ennreal_ofReal
      _ < ∞ := by
        rw [hbal]
        refine ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (lintegral_mono_ae ?_) hfin, hfin⟩
        filter_upwards [hp] with x hx
        rw [neg_sub]
        exact ENNReal.ofReal_le_ofReal (sub_le_self _ hx)
  refine ⟨hi, sub_eq_zero.mp ?_⟩
  rw [← integral_sub hi hu, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f := fun x => v x - u x) (hi.sub hu)]
  exact sub_eq_zero.mpr (congrArg ENNReal.toReal hbal)

end InvariantGraphs
