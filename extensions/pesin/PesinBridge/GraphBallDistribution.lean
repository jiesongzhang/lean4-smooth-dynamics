module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Mass distribution on a measurable block

An upper bound restricted to rational small scales and centers in a block
suffices to control Hausdorff dimension. Testing on rational radii lets
the application form good blocks by countable intersections.
-/

@[expose] public section

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace InvariantGraphs

variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {φ : X → Y}

private theorem le_rpow_of_rat {m C a ε t : ℝ} (hε : a < ε) (ht : 0 ≤ t)
    (h : ∀ q : ℚ, a < q → (q : ℝ) < ε → m ≤ C * (q : ℝ) ^ t) :
    m ≤ C * a ^ t := by
  by_contra! hm
  have hc : ContinuousAt (fun r : ℝ => C * r ^ t) a :=
    continuousAt_const.mul (Real.continuousAt_rpow_const a t (.inr ht))
  have he : ∀ᶠ r in 𝓝 a, C * r ^ t < m := hc.preimage_mem_nhds (Iio_mem_nhds hm)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (he.and (gt_mem_nhds hε))
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_add_of_pos_right a hδ)
  have hb : (q : ℝ) ∈ ball a δ := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
    linarith
  exact (not_lt.mpr (h q hq (hsub hb).2)) (hsub hb).1

/-- A Frostman bound on the pushforward of a block gives a dimension
lower bound on every set of positive mass under that pushforward. -/
theorem le_dimH_of_block_ball_bound (hφ : Measurable φ)
    {P : Set X} (hP : MeasurableSet P) {C ε t : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (h : ∀ x ∈ P, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < ε →
      μ.real ((φ ⁻¹' closedBall (φ x) (q : ℝ)) ∩ P) ≤ C * (q : ℝ) ^ t)
    {E : Set Y} (hE : 0 < μ ((φ ⁻¹' E) ∩ P)) : ENNReal.ofReal t ≤ dimH E := by
  by_cases ht : 0 ≤ t
  · let ρ := (μ.restrict P).map φ
    have hρ : μ ((φ ⁻¹' E) ∩ P) ≤ ρ E := by
      rw [← Measure.restrict_apply' hP]
      exact Measure.le_map_apply hφ.aemeasurable E
    have hdom : (ENNReal.ofReal C)⁻¹ • ρ ≤ (μH[t] : Measure Y) := by
      apply Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (ε / 2)) (by positivity)
      intro A hA
      rw [smul_apply, smul_eq_mul,
        ENNReal.inv_mul_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hC) ENNReal.ofReal_ne_top]
      refine (measure_mono (μ := ρ) (subset_closure (s := A))).trans ?_
      unfold ρ
      rw [Measure.map_apply hφ isClosed_closure.measurableSet, Measure.restrict_apply' hP]
      rcases ((φ ⁻¹' closure A) ∩ P).eq_empty_or_nonempty with he | ⟨x, hx, hxp⟩
      · rw [he, measure_empty]
        exact zero_le
      have hb : Bornology.IsBounded A :=
        isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA)
      have hd : diam A < ε := by
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
        rw [ENNReal.toReal_ofReal (by positivity)] at hle
        exact hle.trans_lt (half_lt_self hε)
      have hreal : μ.real ((φ ⁻¹' closure A) ∩ P) ≤ C * diam A ^ t := by
        apply le_rpow_of_rat hd ht
        intro q hq hq'
        have hi : closure A ⊆ closedBall (φ x) (q : ℝ) := by
          intro y hy
          apply mem_closedBall.mpr
          refine (dist_le_diam_of_mem hb.closure hy hx).trans ?_
          rw [diam_closure]
          exact hq.le
        exact (measureReal_mono (inter_subset_inter (preimage_mono hi) (Subset.refl P))).trans
          (h x hxp q (diam_nonneg.trans_lt hq) hq')
      have he := ENNReal.ofReal_le_ofReal hreal
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
        ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_rpow_of_nonneg diam_nonneg ht,
        diam, ENNReal.ofReal_toReal hb.ediam_ne_top] at he
      exact he
    have hac : ρ ≪ μH[t] :=
      (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)).trans
        (Measure.absolutelyContinuous_of_le hdom)
    rw [ENNReal.ofReal_eq_coe_nnreal ht]
    apply le_dimH_of_hausdorffMeasure_ne_zero
    intro he
    exact (hE.trans_le hρ).ne' (hac he)
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge ht)]
    exact zero_le

end InvariantGraphs
