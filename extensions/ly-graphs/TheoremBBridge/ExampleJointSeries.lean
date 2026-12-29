import TheoremBBridge.ExampleSeries
import TheoremBBridge.ExampleHaarSlice

/-!
# Joint continuity of the translation on the expanding lines
-/

open Set Filter Topology Real
open InvariantGraphs.ExampleCat

namespace LedrappierYoung.CatModel
noncomputable section

variable {c : ℝ}

theorem strip_convergence (hc : 1 < c) (hl : c < lam) (R : ℝ) :
    TendstoUniformlyOn (fun n (p : X × ℝ) => scaledGap c p.1 (E p.2 p.1) n)
      (fun p => defect c p.1 (E p.2 p.1)) atTop {p | |p.2| < R} := by
  have hp := zero_lt_one.trans one_lt_lam
  have hr := (div_lt_one hp).mpr hl
  have hq := div_pos (zero_lt_one.trans hc) hp
  have hlim : Tendsto (fun n : ℕ => (π * R / lam) * (c / lam) ^ n / (1 - c / lam))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hr).const_mul
      (π * R / lam)).div_const (1 - c / lam)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn p hp'
  rw [dist_comm]
  refine (gap_tail hc hl p.1 p.2 n).trans_lt (lt_of_le_of_lt ?_ hn)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_of_lt (show |p.2| < R from hp')) pi_pos.le) hp.le)
    (pow_pos hq n).le) (sub_pos.mpr hr).le

theorem joint_defect (hc : 1 < c) (hl : c < lam) :
    Continuous (fun p : X × ℝ => defect c p.1 (E p.2 p.1)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let R := |p.2| + 1
  have hs : {q : X × ℝ | |q.2| < R} ∈ 𝓝 p :=
    (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (show |p.2| < R from lt_add_of_pos_right _ one_pos)
  have hu := (strip_convergence hc hl R).continuousOn (Eventually.frequently
    (.of_forall fun n =>
    ((continuous_scaledGap hc n).comp (continuous_fst.prodMk continuous_line)).continuousOn))
  exact (hu p (mem_of_mem_nhds hs)).continuousAt hs

theorem joint_translation (hc : 1 < c) (hl : c < lam) :
    Continuous (fun p : X × ℝ => translation c p.1 p.2) := by
  exact (((continuous_height hc).comp continuous_line).sub
    ((continuous_height hc).comp continuous_fst)).sub (joint_defect hc hl)

end
end LedrappierYoung.CatModel
