import TheoremBBridge.ExampleHaarDefect
import TheoremBBridge.ExampleBaseLeaf

/-!
# Fast tracking in a graph is the zero set of the limiting difference

Above the selected vertical rate the limit must vanish on pairs in the
same fast leaf. Conversely a zero limit gives decay at the rate of the
base. On each short parameter interval the test is continuous.
-/

open Filter Real Set MeasureTheory
open scoped Topology
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane} {x y : X}

theorem continuousOn_line_defect (hc : 1 < c) (hl : c < lam) (x : X) :
    ContinuousOn (fun u => defect c x (E u x)) (Ioo (-1) 1) := by
  have hp := zero_lt_one.trans one_lt_lam
  have hr : c / lam < 1 := (div_lt_one hp).mpr hl
  have ht : TendstoUniformlyOn (fun n u => scaledGap c x (E u x) n)
      (fun u => defect c x (E u x)) atTop (Ioo (-1) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hq : 0 < c / lam := div_pos (zero_lt_one.trans hc) hp
    have hlim : Tendsto (fun n : ℕ => (π * 1 / lam) * (c / lam) ^ n / (1 - c / lam))
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hr).const_mul
        (π * 1 / lam)).div_const (1 - c / lam)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn u hu
    rw [dist_comm]
    refine (gap_tail hc hl x u n).trans_lt (lt_of_le_of_lt ?_ hn)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_lt.mpr hu).le pi_pos.le) hp.le)
      (pow_pos hq n).le) (sub_pos.mpr hr).le
  apply ht.continuousOn
  apply Eventually.frequently
  exact Eventually.of_forall fun n =>
    ((continuous_scaledGap hc n).comp ((continuous_const (y := x)).prodMk
      (continuous_orbit x))).continuousOn

theorem chart_distance (i : Bool) (c : ℝ) (x y : X) :
    dist (chartPoint (sectionMap i c x)) (chartPoint (sectionMap i c y)) =
      max (dist x y) |height c x - height c y| := by
  rw [Prod.dist_eq]
  simp only [chartPoint,sectionMap,coords_embed,dist_axis]

theorem defect_zero_of_decay (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) {s C : ℝ} (hs : log c < s)
    (hd : ∀ᶠ n : ℕ in atTop, dist (F.symm^[n] (sectionMap i c x))
      (F.symm^[n] (sectionMap i c y)) ≤ C * exp (-s * n)) :
    defect c x y = 0 := by
  obtain ⟨B,hB,hg⟩ := chart_comparison h
  have hb : ∀ᶠ n : ℕ in atTop, |scaledGap c x y n| ≤
      B * C * exp (-(s - log c) * n) := by
    filter_upwards [hd] with n hn
    rw [backward_graph h,backward_graph h] at hn
    have h₁ := (hg _ _).1.trans (mul_le_mul_of_nonneg_left hn (zero_le_one.trans hB))
    rw [chart_distance,abs_sub_comm] at h₁
    rw [scaledGap,abs_mul,abs_of_pos (pow_pos (zero_lt_one.trans hc) n)]
    refine (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h₁)
      (pow_pos (zero_lt_one.trans hc) n).le).trans_eq ?_
    rw [show -(s-log c) * n = (n:ℝ) * log c + -s * n by ring,
      exp_add,exp_nat_mul,exp_log (zero_lt_one.trans hc)]
    ring
  have hlim : Tendsto (fun n : ℕ => B * C * exp (-(s - log c) * n)) atTop (𝓝 0) := by
    have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr hs)
    simpa only [neg_mul,Function.comp_def,mul_zero] using
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).const_mul (B*C)
  apply Tendsto.limsup_eq
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (.of_forall fun _ => abs_nonneg _) hb hlim)

theorem defect_zero_of_fast (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (ht : log c ≤ t)
    (hy : sectionMap i c y ∈ FastLeaf F.toEquiv t (sectionMap i c x)) :
    defect c x y = 0 := by
  obtain ⟨s,hs,_,_,hd⟩ := hy
  exact defect_zero_of_decay h hc (ht.trans_lt hs) hd

theorem fast_of_defect_zero (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (ht : t < log lam) (hf : ∃ u, E u x = y)
    (hd : defect c x y = 0) :
    sectionMap i c y ∈ FastLeaf F.toEquiv t (sectionMap i c x) := by
  obtain ⟨u,rfl⟩ := hf
  obtain ⟨B,hB,hg⟩ := chart_comparison h
  let A := π * |u| / lam / (1 - c / lam)
  have hb := zero_le_one.trans hB
  refine ⟨log lam,ht,B * max (|u| / 2) A,
    mul_nonneg hb (le_max_of_le_left (by positivity)),?_⟩
  have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (log_pos one_lt_lam)
  have hlim : Tendsto (fun n : ℕ => |u| * exp (-log lam * n)) atTop (𝓝 0) := by
    simpa only [neg_mul,Function.comp_def,mul_zero] using
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).const_mul |u|
  filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  change dist (F.symm^[n] (sectionMap i c x))
    (F.symm^[n] (sectionMap i c (E u x))) ≤ _
  rw [backward_graph h,backward_graph h,mul_assoc]
  refine (hg _ _).2.trans (mul_le_mul_of_nonneg_left ?_ hb)
  have he := defect_error hc hl x u n
  rw [hd,mul_zero, sub_zero] at he
  rw [chart_distance,abs_sub_comm,line_distance x u n hn,
    max_mul_of_nonneg _ _ (exp_pos _).le]
  exact max_le_max le_rfl he

/-- At a cut strictly above the chosen vertical exponent, every graph
point in a backward tube over the base fast leaf is itself fast. -/
theorem graph_tube_fast (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (ht : log c < t) (hu : t < log lam)
    (hf : y ∈ FastLeaf T t x) {R : ℝ}
    (hy : sectionMap i c y ∈ Tube F.toEquiv t R (sectionMap i c x)) :
    sectionMap i c y ∈ FastLeaf F.toEquiv t (sectionMap i c x) :=
  fast_of_defect_zero h hc hl hu (fast_subset_line ((log_pos hc).trans ht).le hf)
    (defect_zero_of_decay h hc ht (Eventually.of_forall hy))

end
end LedrappierYoung.CatModel
