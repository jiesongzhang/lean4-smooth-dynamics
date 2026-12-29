import TheoremBBridge.FastGraph
import CenterEntropy

/-!
# A graph with three expanding and two contracting rates

The dimension identity and the endpoint alternatives precede any
strict-gain argument. In particular a separate geometric proof of
strict gain can be applied after computing the dimension.
-/

open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs InvariantGraphs.SpectralOrder
open SmoothDynamics.Frame SmoothDynamics.LocalDimension InvariantGraphs.LedrappierYoung
open scoped ENNReal NNReal

namespace LedrappierYoung

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {F : Y ≃ᵐ Y} {L B : ℕ → Label Y} {δ ε : ℕ → ℝ} {a c b h : ℝ}

omit [CompactSpace Y] [IsProbabilityMeasure ν] in
theorem lowerHD_eq_measureLowerDimH :
    lowerHD ν = ErgodicTheory.Multifractal.measureLowerDimH ν := by
  refine le_antisymm (le_iInf₂ fun E hE => SmoothDynamics.GraphDimension.lowerHD_le_dimH (pos_iff_ne_zero.mpr hE)) ?_
  exact le_iInf fun E => le_iInf₂ fun _ hE => iInf₂_le_of_le E hE.ne' le_rfl

/-- Dimension and equality criteria for the lifted probability. The
lower endpoint detects exactly when the first partial entropy is full. -/
def CenterLaw (ν : Measure Y) (a c h : ℝ) : Prop :=
  let D := 3 + ((a - c)⁻¹ - a⁻¹) * (a - h)
  c ≤ h ∧ h ≤ a ∧ InvariantGraphs.LedrappierYoung.Exact ν D ∧
    3 ≤ D ∧ D ≤ 3 + c / a ∧ (D = 3 + c / a ↔ h = c) ∧
    (D = 3 ↔ h = a) ∧ (ENNReal.ofReal 3 < lowerHD ν ↔ h < a)

omit [CompactSpace Y] [IsProbabilityMeasure ν] in
theorem centerLaw_of_exact (hc : 0 < c) (hsep : 2*c < a)
    (hl : c ≤ h) (hu : h ≤ a)
    (hD : InvariantGraphs.LedrappierYoung.Exact ν
      (3 + ((a - c)⁻¹ - a⁻¹) * (a - h))) : CenterLaw ν a c h := by
  have ha : 0 < a := by linarith
  have hac : 0 < a - c := by linarith
  have hw : 0 < (a - c)⁻¹ - a⁻¹ := sub_pos.mpr ((inv_lt_inv₀ ha hac).mpr (by linarith))
  have hmax : 3 + c / a = 3 + ((a - c)⁻¹ - a⁻¹) * (a - c) := by field_simp; ring
  refine ⟨hl, hu, hD, le_add_of_nonneg_right (mul_nonneg hw.le (sub_nonneg.mpr hu)),
    ?_, ?_, ?_, ?_⟩
  · rw [hmax]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) hw.le) _
  · rw [hmax, add_right_inj, mul_right_inj' hw.ne']
    exact sub_right_inj
  · rw [add_eq_left, mul_eq_zero, or_iff_right hw.ne', sub_eq_zero, eq_comm]
  · rw [lowerHD_eq_measureLowerDimH, hD.2.2, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by norm_num : (0:ℝ) ≤ 3), lt_add_iff_pos_right, mul_pos_iff_of_pos_left hw, sub_pos]

/-- If the first inverse level has dimension zero, the next carries
all the entropy. We assume no value for either partial entropy. -/
theorem inverse_center_dimension
    (J : InvariantGraphs.LedrappierYoung.FlagFormula ν F.symm.toEquiv B 2
      (speed (fun i => -centerGraphRates a c b i.rev)) ε)
    (hs : 0 < a+c) (hks : ksEntropy ν F = ((a+c : ℝ) : EReal))
    (he : MeasurePreserving F ν ν) (hz : ε 1 = 0) : ε 2 = 1 := by
  have h₀ : flagEntropy ν F.symm.toEquiv B 0 = 0 := rfl
  have h₁ : flagEntropy ν F.symm.toEquiv B 1 = 0 := by
    simpa [h₀, hz, J.zero] using J.step 0 (by decide)
  have h₂ := EReal.coe_eq_coe_iff.mp
    (J.endpoint.trans ((TwoSided.ksEntropy_symm (T := F) he).trans hks))
  have hh := J.step 1 (by decide)
  change flagEntropy ν F.symm.toEquiv B 2 - _ = -(-(a+c)) * (ε 2 - _) at hh
  rw [h₂, h₁, hz, neg_neg, sub_zero, sub_zero] at hh
  exact mul_left_cancel₀ hs.ne' (hh.symm.trans (mul_one _).symm)

end LedrappierYoung
