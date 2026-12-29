import TheoremBBridge.ExampleHolder

/-!
# Lipschitz regularity along the contracting line

The height series is uniformly Lipschitz under translations along the
stable eigenvector. The same estimate holds in the ambient projective
metric, with a constant uniform over the graph.
-/

open Real Set
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace InvariantGraphs.ExampleCat
noncomputable section

def catSlope := lam - 2

theorem catSlope_mem : catSlope ∈ Icc (0 : ℝ) 1 := by
  have h₀ : 1 ≤ √5 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₁ : √5 ≤ 3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  unfold catSlope lam
  constructor <;> linarith

def stableLine (v : ℝ) (x : X) : X :=
  (x.1 + ((-catSlope * v : ℝ) : UnitAddCircle), x.2 + (v : UnitAddCircle))

theorem stable_action (v : ℝ) (x : X) :
    T (stableLine v x) = stableLine ((1-catSlope)*v) (T x) := by
  have hs : catSlope ^ 2 = 1 - catSlope := by
    unfold catSlope
    linarith only [lam_relation]
  have h₁ : -catSlope * ((1-catSlope)*v) = -catSlope*v + -catSlope*v + v := by
    linarith only [congrArg (· * v) hs]
  have h₂ : (1-catSlope)*v = -catSlope*v + v := by ring
  apply Prod.ext
  · change (stableLine v x).1 + (stableLine v x).1 + (stableLine v x).2 =
      x.1 + x.1 + x.2 + ((-catSlope * ((1-catSlope)*v) : ℝ) : UnitAddCircle)
    rw [h₁,AddCircle.coe_add,AddCircle.coe_add]
    simp only [stableLine]
    abel
  · change (stableLine v x).1 + (stableLine v x).2 =
      x.1 + x.2 + (((1-catSlope)*v : ℝ) : UnitAddCircle)
    rw [h₂,AddCircle.coe_add]
    simp only [stableLine]
    abel

theorem stable_dist (x : X) (v : ℝ) : dist (stableLine v x) x ≤ |v| := by
  have hd (w : ℝ) : ‖(w : UnitAddCircle)‖ ≤ |w| := by
    rw [← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  simp only [stableLine,add_sub_cancel_left]
  refine max_le ((hd _).trans ?_) (hd _)
  rw [abs_mul,abs_neg,abs_of_nonneg catSlope_mem.1]
  exact mul_le_of_le_one_left (abs_nonneg _) catSlope_mem.2

theorem stable_orbit_dist (x : X) (v : ℝ) (n : ℕ) :
    dist (T^[n] (stableLine v x)) (T^[n] x) ≤ |v| := by
  rw [ScalarExample.iterate_action stable_action]
  refine (stable_dist _ _).trans ?_
  rw [abs_mul,abs_pow,abs_of_nonneg (sub_nonneg.mpr catSlope_mem.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
    (sub_nonneg.mpr catSlope_mem.2) (sub_le_self _ catSlope_mem.1))

/-- The forcing terms are uniformly Lipschitz on a stable line at
every forward time. Summing their geometric majorant suffices. -/
theorem stable_height {c : ℝ} (hc : 1 < c) (x : X) (v : ℝ) :
    |height c (stableLine v x) - height c x| ≤
      c⁻¹ * (1-c⁻¹)⁻¹ * (2*π) * |v| := by
  have hp := zero_lt_one.trans hc
  have hi := inv_lt_one_of_one_lt₀ hc
  have hs := ScalarExample.summable (P := T) hc bound
  have hg := summable_geometric_of_lt_one (inv_pos.mpr hp).le hi
  have hdiff (n : ℕ) :
      ‖c⁻¹ ^ n * ψ (T^[n] (stableLine v x)) - c⁻¹ ^ n * ψ (T^[n] x)‖ ≤
        c⁻¹ ^ n * (2 * π * |v|) := by
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < c⁻¹ ^ n)]
    refine mul_le_mul_of_nonneg_left ((forcing_dist _ _).trans ?_) (by positivity)
    have hd := stable_orbit_dist x v n
    rw [Prod.dist_eq] at hd
    exact mul_le_mul_of_nonneg_left (max_le_iff.mp hd).1 (by positivity)
  have hn := ((hs (stableLine v x)).sub (hs x)).norm
  unfold height ScalarExample.graph ScalarExample.series
  rw [← mul_sub,← (hs _).tsum_sub (hs _),abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hp),
    ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum hdiff (hg.mul_right (2*π*|v|)))) (inv_pos.mpr hp).le).trans_eq ?_
  rw [tsum_mul_right,tsum_geometric_of_lt_one (inv_pos.mpr hp).le hi]
  ring

end
end InvariantGraphs.ExampleCat

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

theorem stable_graph (h : GraphProperties F (sectionMap i c) a b c) (hc : 1 < c) :
    ∃ K > (0 : ℝ), ∀ (x : X) (v : ℝ),
      dist (sectionMap i c (stableLine v x)) (sectionMap i c x) ≤ K * |v| := by
  obtain ⟨B,hB,hg⟩ := chart_comparison h
  have hb := zero_lt_one.trans_le hB
  refine ⟨B * max 1 (c⁻¹ * (1-c⁻¹)⁻¹ * (2*π)),by positivity,fun x v => ?_⟩
  refine (hg _ _).2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  rw [Prod.dist_eq,max_mul_of_nonneg _ _ (abs_nonneg v),one_mul]
  simp only [chartPoint,sectionMap,coords_embed,dist_axis]
  exact max_le_max (stable_dist x v) (stable_height hc x v)

end
end LedrappierYoung.CatModel
