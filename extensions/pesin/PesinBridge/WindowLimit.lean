module

public import SmoothDynamics.GraphDimension

/-!
# Removing the slack from a graph dimension estimate

Clearing the positive denominators before taking limits also rules out a
nonpositive upper vertical rate when the entropy loss is positive and the
graph dimension is finite.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal
open SmoothDynamics.GraphDimension

namespace InvariantGraphs

/-- The finite dimension bound forces a positive rate `b`. The endpoint
gain follows by approaching the four parameters from the allowed sides. -/
theorem window_limit {τ a b Δ d : ℝ} {H : ℝ≥0∞} (hτ : 0 < τ) (hτa : τ < a)
    (hba : b < a) (hΔ : 0 < Δ) (hd : 0 ≤ d) (hH : H < ⊤)
    (hwin : ∀ c s D q : ℝ, max 0 b < c → c < s → τ < s → s < a → D < Δ →
      q < (1 / c - 1 / s) * D → ENNReal.ofReal (d + q) ≤ H) :
    0 < b ∧ ENNReal.ofReal (d + (1 / b - 1 / a) * Δ) ≤ H ∧
      d < d + (1 / b - 1 / a) * Δ := by
  have ha := hτ.trans hτa
  have hcs (c s : ℝ) (hc : max 0 b < c) (hcs : c < s) (hts : τ < s) (hs : s < a) :
      (s - c) * Δ ≤ c * s * (H.toReal - d) := by
    have hc0 := (max_lt_iff.mp hc).1
    have hs0 := hc0.trans hcs
    have ht : Tendsto (fun D => (s - c) * D) (𝓝[<] Δ) (𝓝 ((s - c) * Δ)) :=
      (continuous_const.mul continuous_id).continuousWithinAt
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with D hD
    have hw : (1 / c - 1 / s) * D ≤ H.toReal - d := by
      apply le_of_forall_lt_imp_le_of_dense
      intro q hq
      rw [le_sub_iff_add_le, add_comm]
      exact (ENNReal.ofReal_le_iff_le_toReal hH.ne).mp (hwin c s D q hc hcs hts hs hD hq)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw (mul_pos hc0 hs0).le)
    field_simp
  have hca (c : ℝ) (hc : max 0 b < c) (hca : c < a) :
      (a - c) * Δ ≤ c * a * (H.toReal - d) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[<] a) (𝓝 a) := tendsto_id'.mpr nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto ((ht.sub_const c).mul_const Δ)
      ((ht.const_mul c).mul_const (H.toReal - d)) ?_
    filter_upwards [Ioo_mem_nhdsLT (max_lt_iff.mpr ⟨hca, hτa⟩)] with s hs
    exact hcs c s hc (max_lt_iff.mp hs.1).1 (max_lt_iff.mp hs.1).2 hs.2
  have hend : (a - max 0 b) * Δ ≤ max 0 b * a * (H.toReal - d) := by
    have ht : Tendsto (fun c : ℝ => c) (𝓝[>] (max 0 b)) (𝓝 (max 0 b)) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto ((ht.const_sub a).mul_const Δ)
      ((ht.mul_const a).mul_const (H.toReal - d)) ?_
    filter_upwards [Ioo_mem_nhdsGT (max_lt_iff.mpr ⟨ha, hba⟩)] with c hc
    exact hca c hc.1 hc.2
  have hb : 0 < b := by
    by_contra! hb
    rw [max_eq_left hb, sub_zero, zero_mul, zero_mul] at hend
    exact (mul_pos ha hΔ).not_ge hend
  rw [max_eq_right hb.le] at hend
  have hgain := mul_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hb hba)) hΔ
  refine ⟨hb, ?_, lt_add_of_pos_right _ hgain⟩
  rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hH.ne,
    ENNReal.toReal_ofReal (add_nonneg hd hgain.le), add_comm, ← le_sub_iff_add_le]
  apply (mul_le_mul_iff_right₀ (mul_pos hb ha)).mp
  refine le_trans (le_of_eq ?_) hend
  field_simp

/-- The image carries the whole pushforward, even for a merely measurable graph. -/
theorem lowerHD_map_le_dimH_range {X Y : Type*} [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X}
    [IsProbabilityMeasure μ] {φ : X → Y} (hφ : Measurable φ) :
    lowerHD (μ.map φ) ≤ dimH (range φ) := by
  simpa using lowerHD_map_le_dimH_image (μ := μ) hφ.aemeasurable
    (show 0 < μ univ by simp)

end InvariantGraphs
