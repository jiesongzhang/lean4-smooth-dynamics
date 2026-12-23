module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Comparing ball growth with Hausdorff measure

A bound on open balls yields the same bound on arbitrary sets in terms
of their diameters, by taking a limit from larger radii. The argument
also covers diameter zero and dimension zero.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology Module
open scoped ENNReal MeasureTheory

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {k : ℕ} {C : ℝ}

/-- The normalized measure is dominated by Hausdorff measure. -/
theorem le_hausdorff_of_ball_bound (hC : 0 < C)
    (h : ∀ z r, 0 < r → μ.real (ball z r) ≤ C * r ^ (k : ℝ)) :
    (ENNReal.ofReal C)⁻¹ • μ ≤ (μH[(k : ℝ)] : Measure X) := by
  apply Measure.le_hausdorffMeasure _ _ 1 zero_lt_one
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have hb : Bornology.IsBounded s :=
    isBounded_iff_ediam_ne_top.mpr (hs.trans_lt ENNReal.one_lt_top).ne
  have ht : Tendsto (fun r : ℝ => C * r ^ k) (𝓝[>] (diam s)) (𝓝 (C * diam s ^ k)) :=
    (continuous_const.mul (continuous_id.pow k)).continuousWithinAt
  have hd : μ.real s ≤ C * diam s ^ k := by
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : diam s < r := hr
    have hi : s ⊆ ball z r :=
      fun _ hx => mem_ball.mpr ((dist_le_diam_of_mem hb hx hz).trans_lt hr')
    have hball := h z r (diam_nonneg.trans_lt hr')
    rw [Real.rpow_natCast] at hball
    exact (measureReal_mono hi).trans hball
  have he := ENNReal.ofReal_le_ofReal hd
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s), ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_pow diam_nonneg, diam, ENNReal.ofReal_toReal hb.ediam_ne_top] at he
  rw [smul_apply, smul_eq_mul, ENNReal.rpow_natCast,
    ENNReal.inv_mul_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hC) ENNReal.ofReal_ne_top]
  exact he

/-- An upper power bound on balls implies absolute continuity in
the corresponding Hausdorff dimension. -/
theorem ac_hausdorff_of_ball_bound (hC : 0 < C)
    (h : ∀ z r, 0 < r → μ.real (ball z r) ≤ C * r ^ (k : ℝ)) :
    μ ≪ (μH[(k : ℝ)] : Measure X) :=
  (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)).trans
    (Measure.absolutelyContinuous_of_le (le_hausdorff_of_ball_bound hC h))

/-- Hausdorff measure in a finite dimensional normed parameter space
has the requisite ball estimate on every restriction. -/
theorem exists_restrict_ball_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (B : Set E) :
    ∃ C : ℝ, ∀ z r, 0 < r →
      ((μH[finrank ℝ E] : Measure E).restrict B).real (ball z r) ≤
        C * r ^ (finrank ℝ E : ℝ) := by
  let ρ := (μH[finrank ℝ E] : Measure E)
  refine ⟨ρ.real (ball 0 1), fun z r hr => ?_⟩
  refine (ENNReal.toReal_mono (measure_ball_ne_top (μ := ρ))
    (Measure.restrict_apply_le (μ := ρ) B (ball z r))).trans ?_
  rw [ρ.addHaar_ball_of_pos z hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    Real.rpow_natCast, mul_comm]
  exact le_rfl

end InvariantGraphs
