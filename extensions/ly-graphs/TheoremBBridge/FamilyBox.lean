import TheoremBBridge.FamilyBoxLower
import TheoremBBridge.FamilyHolder
import TheoremBBridge.ExampleUpperHausdorff

/-!
# Critical covering exponents for the Fourier family

A scalar strip gives an efficient cover of each lift in the actual
projective metric. Combined with expanding-line excursions it gives an
ordinary limit for the covering exponent. This also bounds the Hausdorff
dimension and proves finiteness of Hausdorff measure at the stated power.
-/

open Real Set Filter Metric MeasureTheory
open scoped ENNReal Topology
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open LedrappierYoung.CatModel
open SmoothDynamics.GraphPacking

namespace LedrappierYoung.Fourier
noncomputable section

variable {c : ℝ}

/-- The scalar graph net transports to the projective section with a
constant change of scale on the compact affine patch. -/
theorem lift_cover_upper (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    ∃ C > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ 1 →
      (minCoverCard (range (lift d i c)) r : ℝ) * r ^ 3 ≤ C * r ^ ratio d c := by
  classical
  obtain ⟨K,hK,hg⟩ := patch d i hc
  obtain ⟨B,hB,hb⟩ := value_holder d hc hl
  obtain ⟨hp,hp'⟩ := ratio_mem d hc hl
  have hK' := zero_lt_one.trans_le hK
  refine ⟨(1+B)/4 * (2*K)^3,by positivity,fun r hr hr' => ?_⟩
  let s := r / (2*K)
  have hs : 0 < s := by unfold s; positivity
  have hscale : s * (2*K) = r := div_mul_cancel₀ _ (by positivity)
  have hscale' : K * (2*s) = r := by rw [← hscale]; ring
  have hs' : 2*s ≤ r := (le_mul_of_one_le_left (by positivity) hK).trans_eq hscale'
  obtain ⟨S,hS,hsur⟩ := scalar_cover hB.le hp.le hp'.le hb hs (hs'.trans hr')
  have hmin : minCoverCard (range (lift d i c)) r ≤ S.card := by
    refine (minCoverCard_le (F := S.image (lift d i c)) ?_).trans Finset.card_image_le
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hsur x
    refine ⟨_,Finset.mem_image_of_mem (lift d i c) hy,(hg x y).2.trans ?_⟩
    rw [Prod.dist_eq,Real.dist_eq] at hxy
    obtain ⟨hbase,hval⟩ := max_le_iff.mp hxy
    exact max_le (hbase.trans hs') ((mul_le_mul_of_nonneg_left hval hK'.le).trans_eq hscale')
  calc
    _ ≤ (S.card : ℝ) * r ^ 3 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin) (by positivity)
    _ = (S.card : ℝ) * s ^ 3 * (2*K) ^ 3 := by rw [mul_assoc,← mul_pow,hscale]
    _ ≤ ((1+B)/4 * s ^ ratio d c) * (2*K) ^ 3 :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow hs.le (by linarith) hp.le) (by positivity)

/-- At the critical exponent the costs of minimum equal-radius covers
are bounded both above and away from zero. -/
theorem lift_cover_cost (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      (minCoverCard (range (lift d i c)) r : ℝ) * r ^ (3 - ratio d c) ∈ Icc k K := by
  obtain ⟨k,hk,hlo⟩ := lift_cover_lower d i hc hl
  obtain ⟨K,hK,hhi⟩ := lift_cover_upper d i hc hl
  refine ⟨k,K,hk,hK,fun r hr hr' => ?_⟩
  have he : r ^ (3:ℝ) = r ^ 3 := by norm_num
  rw [Real.rpow_sub hr,he,← mul_div_assoc,mem_Icc,
    le_div_iff₀ (rpow_pos_of_pos hr _),div_le_iff₀ (rpow_pos_of_pos hr _)]
  exact ⟨hlo r hr hr',hhi r hr hr'⟩

/-- The minimum cardinality is computed using arbitrary ambient centers
and closed balls in the global product metric. -/
theorem lift_box_limit (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    Tendsto (fun r : ℝ => log (minCoverCard (range (lift d i c)) r) / -log r)
      (𝓝[>] 0) (𝓝 (3 - ratio d c)) := by
  obtain ⟨k,hk,hlo⟩ := lift_cover_lower d i hc hl
  obtain ⟨K,hK,hhi⟩ := lift_cover_upper d i hc hl
  let N (r : ℝ) := (minCoverCard (range (lift d i c)) r : ℝ)
  have hlim := log_limit_of_power_sandwich (w := fun r => N r * r ^ 3) hk hK
    (fun r hr hr' => ⟨hlo r hr hr',hhi r hr hr'⟩)
  refine ((tendsto_const_nhds (x := (3:ℝ))).sub hlim).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hpos : 0 < N r * r ^ 3 :=
    (mul_pos hk (rpow_pos_of_pos hr.1 _)).trans_le (hlo r hr.1 hr.2.le)
  have hn : 0 < N r := pos_of_mul_pos_left hpos (pow_pos hr.1 _).le
  change 3 - log (N r * r ^ 3) / log r = log (N r) / -log r
  rw [log_mul hn.ne' (pow_pos hr.1 _).ne',log_pow]
  have hlog := (log_neg hr.1 hr.2).ne
  push_cast
  field_simp
  ring

/-- Both the critical lower covering exponent and the upper logarithmic
covering exponent equal `3 - log c / log d.l`. -/
theorem lift_box_dimensions (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    lowerBoxDim (range (lift d i c)) = ENNReal.ofReal (3 - ratio d c) ∧
    limsup (fun r : ℝ => ENNReal.ofReal
      (log (minCoverCard (range (lift d i c)) r) / -log r)) (𝓝[>] 0) =
        ENNReal.ofReal (3 - ratio d c) := by
  have hlim := ENNReal.tendsto_ofReal (lift_box_limit d i hc hl)
  rw [lowerBoxDim_eq_liminf (isCompact_range (continuous_lift d i hc)).totallyBounded]
  exact ⟨hlim.liminf_eq,hlim.limsup_eq⟩

/-- The two axes have strictly different box dimensions when their
fiber expansion factors are distinct. -/
theorem lift_box_strict (d : Data) {a b : ℝ} (ha : 1 < a) (hab : a < b) (hb : b < d.l) :
    lowerBoxDim (range (lift d true b)) < lowerBoxDim (range (lift d false a)) := by
  rw [(lift_box_dimensions d true (ha.trans hab) hb).1,
    (lift_box_dimensions d false ha (hab.trans hb)).1]
  have hlt : ratio d a < ratio d b :=
    div_lt_div_of_pos_right (log_lt_log (zero_lt_one.trans ha) hab) (log_pos d.expanding)
  exact (ENNReal.ofReal_lt_ofReal_iff
    (by linarith [(ratio_mem d ha (hab.trans hb)).2])).mpr (sub_lt_sub_left hlt _)

theorem lift_dimH_le (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    dimH (range (lift d i c)) ≤ ENNReal.ofReal (3 - ratio d c) :=
  (dimH_le_lowerBoxDim (isCompact_range (continuous_lift d i hc)).totallyBounded).trans_eq
    (lift_box_dimensions d i hc hl).1

/-- Finiteness at the upper bound itself follows from the estimate on
all sufficiently small covers. -/
theorem lift_hausdorff_finite (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    μH[3 - ratio d c] (range (lift d i c)) < ∞ := by
  obtain ⟨_,C,_,_,hC⟩ := lift_cover_cost d i hc hl
  have hd : 0 ≤ 3 - ratio d c := by linarith [(ratio_mem d hc hl).2]
  refine lt_of_le_of_lt (hausdorffMeasure_le_of_cover_cost
    (isCompact_range (continuous_lift d i hc)).totallyBounded (C := C) hd ?_) ENNReal.ofReal_lt_top
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (hC r hr.1 hr.2.le).2

end
end LedrappierYoung.Fourier
