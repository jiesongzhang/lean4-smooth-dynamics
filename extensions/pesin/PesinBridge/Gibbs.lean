module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# An integrated logarithmic inequality with rigidity

Only the numerator needs finite information. The bound on the expected
ratio forces positivity of the denominator and controls its information.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace InvariantGraphs

/-- The expected negative logarithm decreases, with equality only at equal
weights. In particular, positive denominator and integrable information
on the refined partition need not be separate assumptions. -/
theorem gibbs_of_ratio {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p q : X → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q) (hqb : ∀ x, q x ≤ 1)
    (hpos : ∀ᵐ x ∂μ, 0 < (p x).toReal)
    (hint : Integrable (fun x => -Real.log (p x).toReal) μ)
    (hratio : (∫⁻ x, p x / q x ∂μ) ≤ 1) :
    (∀ᵐ x ∂μ, 0 < (q x).toReal) ∧ Integrable (fun x => -Real.log (q x).toReal) μ ∧
    (∫ x, -Real.log (q x).toReal ∂μ) ≤ ∫ x, -Real.log (p x).toReal ∂μ ∧
    ((∫ x, -Real.log (q x).toReal ∂μ) = ∫ x, -Real.log (p x).toReal ∂μ ↔
      ∀ᵐ x ∂μ, (q x).toReal = (p x).toReal) := by
  let r (x : X) := p x / q x
  let u (x : X) := -Real.log (p x).toReal
  let v (x : X) := -Real.log (q x).toReal
  let w (x : X) := (r x).toReal - 1
  have hm : Measurable r := hp.div hq
  have ht : (∫⁻ x, r x ∂μ) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hratio ENNReal.one_lt_top)
  have hfin := ae_lt_top hm ht
  have hqpos : ∀ᵐ x ∂μ, 0 < (q x).toReal := by
    filter_upwards [hpos, hfin] with x hx h
    refine ENNReal.toReal_pos_iff.mpr ⟨pos_iff_ne_zero.mpr ?_, (hqb x).trans_lt ENNReal.one_lt_top⟩
    intro he
    exact h.ne (by unfold r; rw [he, ENNReal.div_zero (ENNReal.toReal_pos_iff.mp hx).1.ne'])
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable ht
  have hw : Integrable w μ := hi.sub (integrable_const 1)
  have hw' : (∫ x, w x ∂μ) ≤ 0 := by
    unfold w
    rw [integral_sub hi (integrable_const 1), integral_toReal hm.aemeasurable hfin,
      integral_const, probReal_univ, one_smul, sub_nonpos]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hratio
  have hlog : ∀ᵐ x ∂μ, 0 < (r x).toReal ∧ v x - u x = Real.log (r x).toReal := by
    filter_upwards [hpos, hqpos] with x hx hy
    unfold r v u
    rw [ENNReal.toReal_div, Real.log_div hx.ne' hy.ne']
    exact ⟨div_pos hx hy, by linarith⟩
  have hb : ∀ᵐ x ∂μ, v x ≤ u x + w x := by
    filter_upwards [hlog] with x hx
    have h : v x - u x ≤ w x := hx.2.trans_le (Real.log_le_sub_one_of_pos hx.1)
    linarith
  have hv : Integrable v μ := by
    apply (hint.add hw).mono' hq.ennreal_toReal.log.neg.aestronglyMeasurable
    filter_upwards [hb] with x hx
    have h : 0 ≤ v x := neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hqb x)))
    change ‖v x‖ ≤ u x + w x
    rwa [Real.norm_of_nonneg h]
  have hu : Integrable u μ := hint
  have hle : (∫ x, v x ∂μ) ≤ ∫ x, u x + w x ∂μ := integral_mono_ae hv (hu.add hw) hb
  rw [integral_add hu hw] at hle
  refine ⟨hqpos, hv, hle.trans (add_le_of_nonpos_right hw'), ?_⟩
  constructor
  · intro he
    change (∫ x, v x ∂μ) = ∫ x, u x ∂μ at he
    have hg : (fun x => u x + w x - v x) =ᵐ[μ] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae
        (hb.mono fun _ hx => sub_nonneg.mpr hx) ((hu.add hw).sub hv)).mp
      have ht' : Integrable (fun x => u x + w x) μ := hu.add hw
      rw [integral_sub ht' hv, integral_add hu hw]
      linarith
    filter_upwards [hg, hlog, hqpos] with x hx hl hq'
    change u x + w x - v x = 0 at hx
    have hr : (r x).toReal = 1 := by
      by_contra hn
      have hh : Real.log (r x).toReal < w x := Real.log_lt_sub_one_of_pos hl.1 hn
      linarith [hl.2]
    unfold r at hr
    rw [ENNReal.toReal_div, div_eq_iff hq'.ne', one_mul] at hr
    exact hr.symm
  · intro he
    exact integral_congr_ae (he.mono fun x hx => congrArg (fun z => -Real.log z) hx)

end InvariantGraphs
