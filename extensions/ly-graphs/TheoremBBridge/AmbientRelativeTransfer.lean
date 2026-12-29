import TheoremBBridge.AmbientJoint

/-!
# Counting with a small support

The reference mass can be restricted separately at every scale.
Normalizing the restriction gives a gain equal to the reciprocal of
the mass of the supporting set.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting


open ProbabilityTheory

variable {Y Z : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Z]
    {ν : Measure Y} [IsProbabilityMeasure ν] {τ : Measure Z} [IsProbabilityMeasure τ]
    {S : Set Y} {R : ℕ → Y → Set Z} {D : ℕ → Set Z} {s b : ℕ → ℝ}

theorem small_support (hS : MeasurableSet S)
    (hR : ∀ n, MeasurableSet {t : Y × Z | t.2 ∈ R n t.1})
    (hD : ∀ n, MeasurableSet (D n)) (hb : ∀ n, 0 ≤ b n)
    (hvol : ∀ᶠ n in atTop, τ.real (D n) ≤ b n)
    (hsub : ∀ᶠ n in atTop, ∀ x ∈ S, R n x ⊆ D n)
    (hov : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ S,
      ∀ z ∈ R n x, z ∈ R n y → dist y x < s n) :
    ∀ᵐ x ∂ν, x ∈ S → ∀ᶠ n in atTop,
      τ.real (R n x) ≤ loss n * ν.real (ball x (s n)) * b n := by
  let bad (n : ℕ) := {x | x ∈ S ∧ loss n * ν.real (ball x (s n)) * b n < τ.real (R n x)}
  have hs : Summable (fun n : ℕ => 1 / loss n) := by
    simpa only [Nat.cast_add, Nat.cast_one, loss] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have ht : Summable (fun n => ν.real (bad n)) := by
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [hvol,hsub,hov] with n hn hm ho
    rw [Real.norm_of_nonneg measureReal_nonneg]
    by_cases hd : τ (D n) = 0
    · have h : bad n = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        rintro x ⟨hx,hx'⟩
        rw [measureReal_def (μ := τ),measure_mono_null (hm x hx) hd,ENNReal.toReal_zero] at hx'
        exact hx'.not_ge (mul_nonneg (mul_nonneg (loss_pos n).le measureReal_nonneg) (hb n))
      rw [h,measureReal_empty]
      exact div_nonneg zero_le_one (loss_pos n).le
    let σ := τ[|D n]
    have : IsProbabilityMeasure σ := cond_isProbabilityMeasure hd
    have hmeas : Measurable fun x => ν.real (ball x (s n)) :=
      (measurable_measure_prodMk_left (ν := ν)
        (show MeasurableSet {t : Y × Y | dist t.2 t.1 < s n} from
          measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)).ennreal_toReal
    have h := weighted_comparison (σ := ν) (τ := σ) (w := fun _ => 1)
      hS (hR n) measurable_const hmeas (fun _ => measureReal_nonneg) (by
        intro x hx y hy
        rw [setLIntegral_const, ENNReal.ofReal_one, one_mul, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact measure_mono fun z hz => ho x hx z hz.1 y hy hz.2) (loss_pos n)
    refine (measureReal_mono ?_).trans h
    rintro x ⟨hx, hbad⟩
    refine ⟨hx,?_⟩
    rw [one_mul, measureReal_def (μ := σ), cond_apply (hD n),
      inter_eq_self_of_subset_right (hm x hx), ENNReal.toReal_mul, ENNReal.toReal_inv]
    exact (lt_inv_mul_iff₀ (ENNReal.toReal_pos hd (measure_ne_top _ _))).mpr
      ((mul_comm _ _).trans_lt ((mul_le_mul_of_nonneg_left hn
        (mul_nonneg (loss_pos n).le measureReal_nonneg)).trans_lt hbad))
  have hsum : (∑' n, ν (bad n)) ≠ ∞ := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ht.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with x hx hxs
  exact hx.mono fun _ hn => le_of_not_gt fun h => hn ⟨hxs,h⟩

end InvariantGraphs.TwoSided.Counting
