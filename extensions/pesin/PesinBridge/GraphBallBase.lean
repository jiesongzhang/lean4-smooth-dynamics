module

public import SmoothDynamics.TransverseDimension
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# A local dimension estimate from absolute continuity

In a second countable metric space, a finite measure absolutely continuous
with respect to Hausdorff measure of dimension `d` has lower local dimension
at least `d` almost everywhere. The exceptional set at a fixed exponent is
covered by enlarged balls selected by the elementary Vitali covering lemma.
No differentiation theorem or covering multiplicity bound is needed.
-/

@[expose] public section

open MeasureTheory Filter Set Metric Topology
open scoped ENNReal MeasureTheory
open SmoothDynamics.TransverseDimension

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {q d : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem ediam_four_ball (x : X) (r : ℝ) :
    ediam (closedBall x (4 * r)) ≤ ENNReal.ofReal (8 * r) := by
  apply ediam_le_of_forall_dist_le
  intro y hy z hz
  exact (dist_triangle_right y z x).trans
    ((add_le_add (mem_closedBall.mp hy) (mem_closedBall.mp hz)).trans_eq (by ring))

/-- The set of points with arbitrarily small balls of mass exceeding
`r ^ q` has finite `q`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_frequently_heavy_le (μ : Measure X) [IsFiniteMeasure μ] (hq : 0 ≤ q) :
    μH[q] {x | ∃ᶠ r : ℝ in 𝓝[>] 0, r ^ q < μ.real (closedBall x r)} ≤
      (ENNReal.ofReal 8) ^ q * μ univ := by
  let B (R : ℝ) := {z : X × ℝ | 0 < z.2 ∧ z.2 ≤ R ∧ z.2 ^ q < μ.real (closedBall z.1 z.2)}
  choose U hU hdis hcover using fun R : ℝ =>
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (B R)
      Prod.fst Prod.snd R (fun _ hz => hz.2.1) 4 (by norm_num)
  have hcount (R : ℝ) : (U R).Countable := by
    apply (hdis R).countable_of_nonempty_interior
    intro z hz
    exact ⟨z.1, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds z.1 (hU R hz).1)⟩
  let _ (R : ℝ) : Countable (U R) := (hcount R).to_subtype
  let T (R : ℝ) (z : U R) := closedBall z.val.1 (4 * z.val.2)
  have hd (R : ℝ) (z : U R) : ediam (T R z) ≤ ENNReal.ofReal (8 * R) :=
    (ediam_four_ball _ _).trans <| ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hU R z.property).2.1 (by norm_num))
  have ht : Tendsto (fun R : ℝ => ENNReal.ofReal (8 * R)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => R) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal (h.const_mul 8)
  refine (Measure.hausdorffMeasure_le_liminf_tsum q _ _ ht T
    (.of_forall hd) ?_).trans ?_
  · filter_upwards [self_mem_nhdsWithin] with R hR
    intro x hx
    have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < R :=
      (eventually_mem_set.mpr self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < R from hR)))
    obtain ⟨r, he, hr0, hrR⟩ := (Frequently.and_eventually hx hr).exists
    obtain ⟨z, hz, hsub⟩ := hcover R (x, r) ⟨hr0, hrR.le, he⟩
    exact mem_iUnion_of_mem (⟨z, hz⟩ : U R) (hsub (mem_closedBall_self hr0.le))
  · refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    apply Eventually.of_forall
    intro R
    let S (z : U R) := closedBall z.val.1 z.val.2
    have hp : Pairwise (Function.onFun Disjoint S) := by
      intro i j hij
      exact hdis R i.property j.property (fun h => hij (Subtype.ext h))
    have he (z : U R) : ediam (T R z) ^ q ≤ (ENNReal.ofReal 8) ^ q * μ (S z) := by
      have hz := hU R z.property
      have hμ := ENNReal.ofReal_le_ofReal hz.2.2.le
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_rpow_of_nonneg hz.1.le hq] at hμ
      refine (ENNReal.rpow_le_rpow (ediam_four_ball _ _) hq).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.mul_rpow_of_nonneg _ _ hq]
      exact mul_le_mul_right hμ _
    refine (tsum_le_tsum (f := fun z => ediam (T R z) ^ q)
      (g := fun z => (ENNReal.ofReal 8) ^ q * μ (S z)) he).trans ?_
    rw [ENNReal.tsum_mul_left, ← measure_iUnion hp (fun _ => measurableSet_closedBall)]
    exact mul_le_mul_right (measure_mono (subset_univ _)) _


/-- For every fixed `q < d`, the upper mass estimate holds at almost every
center if the measure is absolutely continuous with respect to `μH[d]`. -/
theorem ae_closedBall_le_rpow_of_ac_hausdorff (hμ : μ ≪ (μH[d] : Measure X)) (hqd : q < d) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (closedBall x r) ≤ r ^ q := by
  by_cases hq : 0 ≤ q
  · rw [ae_iff]
    simp only [not_eventually, not_le]
    apply hμ
    apply (Measure.hausdorffMeasure_zero_or_top hqd _).resolve_right
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top) (measure_ne_top μ univ))
      (hausdorffMeasure_frequently_heavy_le μ hq)
  · exact .of_forall fun _ =>
      ((tendsto_rpow_neg_nhdsGT_zero (lt_of_not_ge hq)).eventually
        (eventually_ge_atTop (μ.real univ))).mono fun _ h =>
          (measureReal_mono (subset_univ _)).trans h

/-- Absolute continuity gives the lower local exponent needed for
the one-sided graph estimates, including for nonintegral dimensions. -/
theorem ae_lowerExponent_of_ac_hausdorff (hμ : μ ≪ (μH[d] : Measure X)) :
    ∀ᵐ x ∂μ, LowerExponent (fun r => μ.real (closedBall x r)) d := by
  have hb : ∀ᵐ x ∂μ, ∀ q : ℚ, (q : ℝ) < d →
      ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (closedBall x r) ≤ r ^ (q : ℝ) :=
    ae_all_iff.mpr fun _ =>
      ae_all_iff.mpr fun hq => ae_closedBall_le_rpow_of_ac_hausdorff hμ hq
  filter_upwards [hb, Measure.support_mem_ae (μ := μ)] with x hx hxs
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < μ.real (closedBall x r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hm := (Measure.mem_support_iff_forall x).mp hxs _ (closedBall_mem_nhds x hr)
    exact ENNReal.toReal_pos hm.ne' (measure_ne_top μ _)
  refine ⟨hp, fun v hv => ?_⟩
  obtain ⟨q, hq, hqd⟩ := exists_rat_btwn hv
  filter_upwards [hp, hx q hqd, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hpos hu hr hr'
  have hr0 : 0 < r := hr
  have he := Real.log_le_log hpos hu
  rw [Real.log_rpow hr0] at he
  exact hq.le.trans ((le_div_iff_of_neg (Real.log_neg hr0 hr')).mpr he)

end InvariantGraphs
