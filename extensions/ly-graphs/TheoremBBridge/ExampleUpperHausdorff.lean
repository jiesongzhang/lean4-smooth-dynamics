import TheoremBBridge.ExampleHolderDimension
import TheoremBBridge.ExampleHaarGraphs
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension from covers of the two projective graphs

For a totally bounded set, a uniform bound on the cost of minimum
covers along arbitrarily small radii implies finite Hausdorff measure.
This gives the comparison with lower box dimension. The explicit cover
estimate for the two graphs also gives finiteness at the critical power.
-/

open Filter Set Metric MeasureTheory Real
open scoped ENNReal NNReal Topology
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open SmoothDynamics.GraphPacking

namespace SmoothDynamics.GraphPacking

variable {Y : Type*} [MetricSpace Y] {s : Set Y}

/-- The factor of two converts the radius of a covering ball into an
upper bound for its diameter. -/
theorem hausdorffMeasure_le_of_cover_cost [MeasurableSpace Y] [BorelSpace Y]
    (hs : TotallyBounded s) {d C : ℝ} (hd : 0 ≤ d)
    (hcost : ∃ᶠ r : ℝ in 𝓝[>] 0, (minCoverCard s r : ℝ) * r ^ d ≤ C) :
    μH[d] s ≤ ENNReal.ofReal (C * 2 ^ d) := by
  have hex (r : ℝ) : ∃ F : Finset Y, 0 < r → F.card = minCoverCard s r ∧
      ∀ y ∈ s, ∃ z ∈ F, dist y z ≤ r := by
    by_cases hr : 0 < r
    · obtain ⟨F,hF⟩ := exists_minCover hs hr
      exact ⟨F,fun _ => hF⟩
    exact ⟨∅,fun h => (hr h).elim⟩
  choose F hF using hex
  let U (r : ℝ) (z : F r) := closedBall z.val r
  have hu (r : ℝ) (z : F r) : ediam (U r z) ≤ ENNReal.ofReal (2*r) := by
    apply ediam_le_of_forall_dist_le
    intro y hy w hw
    rw [two_mul]
    exact (dist_triangle_right y w z.val).trans (add_le_add (mem_closedBall.mp hy)
      (mem_closedBall.mp hw))
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (2*r)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal (h.const_mul 2)
  refine (Measure.hausdorffMeasure_le_liminf_sum d s _ ht U (.of_forall hu) ?_).trans ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    intro y hy
    obtain ⟨z,hz,hzy⟩ := (hF r hr).2 y hy
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_closedBall.mpr hzy⟩
  refine liminf_le_of_frequently_le ?_
  refine (hcost.and_eventually (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).mono ?_
  rintro r ⟨hc,hr⟩
  refine (Finset.sum_le_sum (fun z _ => ENNReal.rpow_le_rpow (hu r z) hd)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,(hF r hr).1,
    ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2*r) hd,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
    mul_comm ((2:ℝ) ^ d),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by positivity))

/-- Comparison with the critical-exponent formulation of lower box dimension. -/
theorem dimH_le_lowerBoxDim (hs : TotallyBounded s) : dimH s ≤ lowerBoxDim s := by
  borelize Y
  refine dimH_le fun d hd => ?_
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, 1 < (minCoverCard s r : ℝ) * r ^ (d : ℝ) := by
    by_contra! hf
    have hm := hausdorffMeasure_le_of_cover_cost hs d.coe_nonneg hf
    exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm) hd
  rw [← ENNReal.ofReal_coe_nnreal]
  apply CoverGrowth.le_lowerBoxDim
  refine ⟨1,one_pos,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with r h hr F hF
  have hr' : 0 < r := hr
  rw [one_mul,Real.rpow_neg hr'.le]
  exact ((inv_le_iff_one_le_mul₀ (rpow_pos_of_pos hr' _)).mpr h.le).trans
    (Nat.cast_le.mpr (minCoverCard_le hF))

end SmoothDynamics.GraphPacking

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

theorem graph_dimH_le (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) :
    dimH (range (sectionMap i c)) ≤ ENNReal.ofReal (3 - exponent c) :=
  (dimH_le_lowerBoxDim (isCompact_range h.continuous).totallyBounded).trans_eq
    (graph_box_dimensions h hc hl).1

/-- Finiteness at the upper bound itself follows from the estimate on
all sufficiently small covers. -/
theorem graph_hausdorff_finite (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) :
    μH[3 - exponent c] (range (sectionMap i c)) < ∞ := by
  obtain ⟨C,_,hC⟩ := graph_cover_upper h hc hl
  have hd : 0 ≤ 3 - exponent c := by linarith [(exponent_mem hc hl).2]
  refine lt_of_le_of_lt (hausdorffMeasure_le_of_cover_cost
    (isCompact_range h.continuous).totallyBounded (C := C) hd ?_) ENNReal.ofReal_lt_top
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have he : r ^ (3:ℝ) = r ^ 3 := by norm_num
  rw [Real.rpow_sub hr.1,he,← mul_div_assoc,div_le_iff₀ (rpow_pos_of_pos hr.1 _)]
  exact hC r hr.1 hr.2.le

end
end LedrappierYoung.CatModel
