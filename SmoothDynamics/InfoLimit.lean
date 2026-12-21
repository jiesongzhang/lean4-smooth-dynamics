/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite limiting information

A decreasing sequence of conditional probabilities can vanish in the limit, although
every term is strictly positive. If the mean information has finite supremum, monotone
convergence in the extended nonnegative reals rules this out almost everywhere.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace SmoothDynamics.InfoLimit

/-- Finite mean information forces positive limiting probabilities almost everywhere.
In particular the real logarithm at zero never affects the limiting entropy. -/
theorem infoLimit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℕ → X → ℝ} {pInf : X → ℝ} {h : ℝ}
    (hpos : ∀ᵐ x ∂μ, ∀ n, 0 < p n x ∧ p n x ≤ 1)
    (hanti : ∀ᵐ x ∂μ, Antitone (fun n ↦ p n x))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ p n x) atTop (𝓝 (pInf x)))
    (hint : ∀ n, Integrable (fun x ↦ Real.log (p n x)) μ)
    (hh : IsLUB (Set.range (fun n ↦ ∫ x, -Real.log (p n x) ∂μ)) h) :
    (∀ᵐ x ∂μ, 0 < pInf x) ∧ Integrable (fun x ↦ Real.log (pInf x)) μ ∧
      (∫ x, Real.log (pInf x) ∂μ) = -h := by
  let f (n : ℕ) (x : X) := -Real.log (p n x)
  let g (n : ℕ) (x : X) := ENNReal.ofReal (f n x)
  let G (x : X) := ⨆ n, g n x
  have hi (n : ℕ) : Integrable (f n) μ := (hint n).neg
  have hn (n : ℕ) : 0 ≤ᵐ[μ] f n := by
    filter_upwards [hpos] with x hx
    exact neg_nonneg.mpr (Real.log_nonpos (hx n).1.le (hx n).2)
  have hmono : ∀ᵐ x ∂μ, Monotone (fun n ↦ f n x) := by
    filter_upwards [hpos, hanti] with x hx ha i j hij
    exact neg_le_neg (Real.log_le_log (hx j).1 (ha hij))
  have hg (n : ℕ) : AEMeasurable (g n) μ := (hi n).aemeasurable.ennreal_ofReal
  have hgmono : ∀ᵐ x ∂μ, Monotone (fun n ↦ g n x) := by
    filter_upwards [hmono] with x hx i j hij using ENNReal.ofReal_le_ofReal (hx hij)
  have hG : AEMeasurable G μ := AEMeasurable.iSup hg
  have hfin : (∫⁻ x, G x ∂μ) ≠ ∞ := by
    have hub : (∫⁻ x, G x ∂μ) ≤ ENNReal.ofReal h := by
      refine (lintegral_iSup' hg hgmono).le.trans (iSup_le fun n ↦ ?_)
      exact (ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (hh.1 (Set.mem_range_self n)))
    exact (hub.trans_lt ENNReal.ofReal_lt_top).ne
  have hposInf : ∀ᵐ x ∂μ, 0 < pInf x := by
    filter_upwards [hpos, ht, ae_lt_top' hG hfin] with x hx htx hGx
    refine (Real.exp_pos (-(G x).toReal)).trans_le (ge_of_tendsto' htx fun n ↦ ?_)
    have hle : (ENNReal.ofReal (f n x)).toReal ≤ (G x).toReal :=
      ENNReal.toReal_mono hGx.ne (le_iSup (fun k ↦ g k x) n)
    rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos (hx n).1.le (hx n).2))] at hle
    exact (Real.exp_le_exp.mpr (neg_le.mp hle)).trans_eq (Real.exp_log (hx n).1)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (-Real.log (pInf x))) := by
    filter_upwards [hposInf, ht] with x hx htx using (htx.log hx.ne').neg
  have heq : (fun x ↦ (G x).toReal) =ᵐ[μ] (fun x ↦ -Real.log (pInf x)) := by
    filter_upwards [hlim, hgmono, hpos, ht, hposInf] with x hl hm hx htx hpx
    have hv : G x = ENNReal.ofReal (-Real.log (pInf x)) :=
      tendsto_nhds_unique (tendsto_atTop_iSup hm)
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl)
    rw [hv, ENNReal.toReal_ofReal (neg_nonneg.mpr
      (Real.log_nonpos hpx.le (le_of_tendsto' htx fun n ↦ (hx n).2)))]
  have hiInf : Integrable (fun x ↦ -Real.log (pInf x)) μ :=
    (integrable_toReal_of_lintegral_ne_top hG hfin).congr heq
  have hmint : Monotone (fun n ↦ ∫ x, f n x ∂μ) := by
    intro i j hij
    exact integral_mono_ae (hi i) (hi j) (hmono.mono fun _ hx ↦ hx hij)
  have he : (∫ x, -Real.log (pInf x) ∂μ) = h :=
    tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hi hiInf hmono hlim)
      (tendsto_atTop_isLUB hmint hh)
  refine ⟨hposInf, ?_, ?_⟩
  · simpa only [Pi.neg_def, neg_neg] using hiInf.neg
  · rw [integral_neg] at he
    rw [← he, neg_neg]

end SmoothDynamics.InfoLimit
