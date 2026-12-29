import TheoremBRectangles

/-!
# Conditional dimensions at the conditioning centre

A flag theorem may supply an almost sure dimension inside almost every
conditional measure. To use a metric test at the original centre we
recover the diagonal statement by disintegration. A countable sequence
of radii suffices, so no joint measurability of limits through all real
radii is assumed.
-/

open MeasureTheory Filter Metric
open SmoothDynamics.LocalDimension SmoothDynamics.GrowthTransport
open SmoothDynamics.EntropyDimension
open scoped Topology

namespace InvariantGraphs.TwoSided

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] {d : ℝ} {A : Label X}

/-- The diagonal version of conditional exact dimension. -/
theorem at_center (hd : ∀ᵐ x ∂μ, ∀ᵐ y ∂A.law μ x,
    HasLocalDimension (A.law μ x) y d) :
    ∀ᵐ x ∂μ, HasLocalDimension (A.law μ x) x d := by
  let r (n : ℕ) := Real.exp (-(1 : ℝ) * n)
  have hr : HasRate r (-1) := by
    refine ⟨.of_forall fun n => Real.exp_pos _, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold r
    rw [Real.log_exp, ← div_eq_inv_mul, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']
  let D := A.disintegration μ
  let g (n : ℕ) (x : X) := (n : ℝ)⁻¹ * Real.log ((A.law μ x).real (ball x (r n)))
  have hg (n : ℕ) : Measurable (g n) :=
    (D.ball_measurable (r n)).log.const_mul _
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (-d)) := by
    have hm := measurableSet_tendsto (l := atTop) (𝓝 (-d)) hg
    have hbad : MeasurableSet {x | ¬ Tendsto (fun n => g n x) atTop (𝓝 (-d))} := hm.compl
    rw [ae_iff, ← D.total _ hbad]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hd, D.own] with x hx he
    refine ae_iff.mp (show ∀ᵐ y ∂A.law μ x, Tendsto (fun n => g n y) atTop (𝓝 (-d)) from ?_)
    filter_upwards [hx, he] with y hy heq
    unfold g
    rw [heq]
    simpa only [mul_neg, mul_one] using (HasExponent.hasRate hy zero_lt_one hr).2
  filter_upwards [hl, D.ae_ball_pos] with x hx hp
  let := D.finite x
  have hrate : HasRate (fun n => (A.law μ x).real (ball x (r n))) (-d) :=
    ⟨hr.1.mono fun n hn => hp _ hn, hx⟩
  simpa only [div_one] using localDimension_of_rates zero_lt_one hr hrate

/-- Exactness on conditional laws is sufficient input for the ambient
identity, as in the hypothesis of the center graph application. -/
theorem Coding.of_exact {T : X ≃ X} {B : Label X} (H : Coding μ T A B) (ht : Ergodic T μ)
    (d e : ℝ) (hd : ∀ᵐ x ∂μ, LedrappierYoung.Exact (A.law μ x) d)
    (he : ∀ᵐ x ∂μ, LedrappierYoung.Exact (B.law μ x) e) :
    ∀ᵐ x ∂μ, HasLocalDimension μ x (d + e) :=
  (H.exact ht (at_center (hd.mono fun _ h => h.1)) (at_center (he.mono fun _ h => h.1))).1

end InvariantGraphs.TwoSided
