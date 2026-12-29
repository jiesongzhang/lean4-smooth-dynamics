import TheoremBBridge.ExampleHolder
import TheoremBBridge.ExampleHaar
import PesinBridge.WindowTrackingStep

/-!
# Vertical window estimate with the selected scalar rate

A pair of points on the same graph satisfies a global recurrence in
affine coordinates. In the projective metric each coefficient acquires
a ratio of two consecutive metric comparisons. Their product depends
only on the two ends of the window, uniformly over all pairs.
-/

open Real Set MeasureTheory
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

private theorem chart_step (hc : 1 < c) (i : Bool) (x y : X) :
    dist (chartPoint (sectionMap i c (T x))) (chartPoint (sectionMap i c (T y))) ≤
      c * dist (chartPoint (sectionMap i c x)) (chartPoint (sectionMap i c y)) +
        (3 + 2*π) * dist x y := by
  have h₁ : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have h₂ : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  have hT : dist (T x) (T y) ≤ 3 * dist x y := by
    refine max_le ((dist_add_add_le_of_le (dist_add_add_le_of_le h₁ h₁) h₂).trans ?_)
      ((dist_add_add_le_of_le h₁ h₂).trans ?_) <;> linarith [dist_nonneg (x := x) (y := y)]
  have hp := zero_lt_one.trans hc
  have hforce := (forcing_dist x y).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*π))
  have hheight : |height c (T x) - height c (T y)| ≤
      c * |height c x - height c y| + 2*π * dist x y := by
    rw [invariant_height hc,invariant_height hc,add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ hforce)
    rw [abs_mul,abs_of_pos hp]
  have hd (s t : X) : dist (chartPoint (sectionMap i c s)) (chartPoint (sectionMap i c t)) =
      max (dist s t) |height c s - height c t| := by
    rw [Prod.dist_eq]
    simp only [chartPoint,sectionMap,coords_embed,dist_axis]
  rw [hd,hd]
  refine max_le (le_add_of_nonneg_of_le (by positivity)
    (hT.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg)))
    (hheight.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) dist_nonneg)))

private theorem metric_ratio {K v w : ℝ} (hK : 1 ≤ K) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : w ≤ K * v ∧ v ≤ K * w) :
    ∃ q : ℝ, 0 < q ∧ q ≤ K ∧ 1 ≤ K * q ∧ v = q * w := by
  rcases hw.eq_or_lt with he | hw
  · rw [← he,mul_zero] at h
    exact ⟨1,one_pos,hK,by simpa using hK,by rw [← he,mul_zero]; exact h.2.antisymm hv⟩
  have hv' := pos_of_mul_pos_right (hw.trans_le h.1) (zero_le_one.trans hK)
  refine ⟨v/w,div_pos hv' hw,(div_le_iff₀ hw).mpr h.2,?_,(div_mul_cancel₀ _ hw.ne').symm⟩
  rw [← mul_div_assoc,one_le_div hw]
  exact h.1

private theorem ratio_product {K u e : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (hu : log c ≤ u) (he : 0 ≤ e) (q : ℕ → ℝ)
    (hq : ∀ j, 0 < q j) (hlo : ∀ j, 1 ≤ K * q j) (hhi : ∀ j, q j ≤ K)
    (m n : ℕ) (hmn : m ≤ n) :
    ∏ j ∈ Finset.Ico m n, c * q j / q (j+1) ≤
      K * K * exp (u * ((n : ℝ) - m) + e * m) := by
  have hid : ∏ j ∈ Finset.Ico m n, c * q j / q (j+1) = c ^ (n-m) * q m / q n := by
    induction n, hmn using Nat.le_induction with
    | base => simp [(hq m).ne']
    | succ n hmn ih =>
      rw [Finset.prod_Ico_succ_top hmn,ih,Nat.succ_sub hmn,pow_succ]
      field_simp [(hq n).ne',(hq (n+1)).ne']
  have hb : q m / q n ≤ K * K := by
    rw [div_le_iff₀ (hq n),mul_assoc]
    exact (hhi m).trans (le_mul_of_one_le_right (zero_le_one.trans hK) (hlo n))
  have hs : c ^ (n-m) ≤ exp (u * ((n : ℝ) - m) + e * m) := by
    have hdiff : 0 ≤ (n:ℝ) - m := sub_nonneg.mpr (Nat.cast_le.mpr hmn)
    conv_lhs => rw [← exp_log hc,← exp_nat_mul]
    rw [Nat.cast_sub hmn,exp_le_exp,mul_comm]
    exact (mul_le_mul_of_nonneg_right hu hdiff).trans
      (le_add_of_nonneg_right (mul_nonneg he (Nat.cast_nonneg _)))
  rw [hid,mul_div_assoc,mul_comm (c ^ _)]
  exact mul_le_mul hb hs (by positivity) (mul_self_nonneg _)

/-- Uniform coefficients work on the full torus, including the diagonal.
The exponent may be chosen exactly equal to `log c` with zero tempering. -/
theorem vertical_bound_of_le (h : GraphProperties F (sectionMap i c) a b c) (hc : 1 < c)
    {u e : ℝ} (hu : log c ≤ u) (he : 0 ≤ e) :
    VerticalWindowBound haar T (sectionMap i c) u e := by
  obtain ⟨K,hK,hg⟩ := chart_comparison h
  have hk := zero_lt_one.trans_le hK
  have hp := zero_lt_one.trans hc
  refine ⟨fun _ => 0,univ,measurable_const,ae_of_all _ mem_univ,fun _ =>
    ⟨K*K,K*(3 + 2*π),1,one_le_mul_of_one_le_of_one_le hK hK,by positivity,one_pos,?_⟩⟩
  intro x _ _ y
  let X₀ (j : ℕ) := T.symm^[j] x
  let Y₀ (j : ℕ) := T.symm^[j] y
  let w (j : ℕ) := dist (chartPoint (sectionMap i c (X₀ j))) (chartPoint (sectionMap i c (Y₀ j)))
  let v (j : ℕ) := dist (sectionMap i c (X₀ j)) (sectionMap i c (Y₀ j))
  have hq' (j : ℕ) : ∃ q : ℝ, 0 < q ∧ q ≤ K ∧ 1 ≤ K * q ∧ v j = q * w j :=
    metric_ratio hK dist_nonneg dist_nonneg (hg _ _)
  choose q hq hhi hlo hdef using hq'
  refine ⟨fun j => c * q j / q (j+1),fun j => div_pos (mul_pos hp (hq j)) (hq _),
    ratio_product hp hK hu he q hq hlo hhi,?_⟩
  dsimp only
  intro j _
  have hw : w j ≤ c * w (j+1) + (3 + 2*π) * dist (X₀ (j+1)) (Y₀ (j+1)) := by
    have hs (z : X) : T (T.symm^[j+1] z) = T.symm^[j] z := by
      rw [Function.iterate_succ_apply',T.apply_symm_apply]
    simpa only [X₀,Y₀,w,hs] using chart_step hc i (X₀ (j+1)) (Y₀ (j+1))
  change v j ≤ c * q j / q (j+1) * v (j+1) +
    K * (3 + 2*π) * dist (X₀ (j+1)) (Y₀ (j+1))
  rw [hdef j,hdef (j+1),← mul_assoc (_ / _) (q (j+1)),div_mul_cancel₀ _ (hq _).ne']
  refine (mul_le_mul_of_nonneg_left hw (hq j).le).trans ?_
  rw [mul_add,← mul_assoc,mul_comm (q j) c,← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hhi j) (by positivity)) dist_nonneg)

theorem vertical_bound (h : GraphProperties F (sectionMap i c) a b c) (hc : 1 < c)
    {u e : ℝ} (hu : log c < u) (he : 0 < e) :
    VerticalWindowBound haar T (sectionMap i c) u e :=
  vertical_bound_of_le h hc hu.le he.le

end
end LedrappierYoung.CatModel
