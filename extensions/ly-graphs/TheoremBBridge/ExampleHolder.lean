import TheoremBBridge.ExampleAmbient
import Mathlib.Topology.MetricSpace.Holder

/-!
# Global Hölder estimates on the projective cat graphs

The two entries of the expanding eigenvector control both circle distances
under iteration, including displacements transverse to the expanding line.
The invariance equation then gives the sharp exponent for arbitrary pairs
of points on the torus. The final estimate uses the global projective metric.
-/

open Real Set
open scoped NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace InvariantGraphs.ExampleCat
noncomputable section

variable {c : ℝ}

theorem diameter_bound (x y : X) : dist x y ≤ 1 := by
  have h (s t : UnitAddCircle) : dist s t ≤ 1 := by
    rw [dist_eq_norm]
    exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (by norm_num)
  exact max_le (h _ _) (h _ _)

/-- Uniform coordinate estimates obtained from the positive eigenvector
`(1, lam-2)`. They do not require both points to lie on the same line. -/
theorem coordinate_growth (x y : X) (n : ℕ) :
    dist (T^[n] x).1 (T^[n] y).1 ≤ 2 * (lam ^ n * dist x y) ∧
    dist (T^[n] x).2 (T^[n] y).2 ≤ 2 * (lam - 2) * (lam ^ n * dist x y) := by
  induction n with
  | zero =>
    have hv : 1 ≤ 2 * (lam - 2) := by
      have h : 2 ≤ √5 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      unfold lam
      linarith
    simp only [pow_zero,one_mul,Function.iterate_zero_apply]
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (show max (dist x.1 y.1) (dist x.2 y.2) ≤ dist x y from le_rfl)
    exact ⟨h₁.trans (le_mul_of_one_le_left dist_nonneg (by norm_num)),
      h₂.trans (le_mul_of_one_le_left dist_nonneg hv)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc lam]
    constructor
    · refine (dist_add_add_le_of_le (dist_add_add_le_of_le ih.1 ih.1) ih.2).trans_eq ?_
      ring
    · refine (dist_add_add_le_of_le ih.1 ih.2).trans_eq ?_
      linarith only [congrArg (· * (lam ^ n * dist x y)) lam_relation]

theorem forcing_dist (x y : X) : |ψ x - ψ y| ≤ 2 * π * dist x.1 y.1 := by
  obtain ⟨w,hw⟩ := QuotientAddGroup.mk_surjective (x.1 - y.1)
  change (w : UnitAddCircle) = x.1 - y.1 at hw
  have hz : (((round w : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round w,by rw [zsmul_eq_mul,mul_one]⟩
  let u := w - round w
  have hu : (u : UnitAddCircle) = x.1 - y.1 := by
    rw [show u = w - round w from rfl,AddCircle.coe_sub,hz,sub_zero,hw]
  have hd : dist x.1 y.1 = |u| := by rw [dist_eq_norm,← hw,UnitAddCircle.norm_eq]
  have he : ψ (E (2*u) y) = ψ x := by
    simp only [ψ,E,show 2*u/2 = u by ring,hu,add_sub_cancel]
  have h := lip (2*u) y
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  rw [hd]
  exact h.trans_eq (by ring)

private theorem scaled_pair (hc : 1 < c) (hl : c < lam) (x y : X) (n : ℕ) :
    |height c x - height c y| + (4 * π) / (lam - c) * dist x y ≤
      c⁻¹ ^ n * (|height c (T^[n] x) - height c (T^[n] y)| +
        (4 * π) / (lam - c) * (lam ^ n * dist x y)) := by
  have hp := zero_lt_one.trans hc
  let A := (4 * π) / (lam - c)
  have hA : A * (lam - c) = 4 * π := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    rw [pow_succ c⁻¹,pow_succ' lam,mul_assoc (c⁻¹ ^ n),mul_assoc lam,
      Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_inv_mul_iff₀ hp]
    have hf : |ψ (T^[n] x) - ψ (T^[n] y)| ≤ 4 * π * (lam ^ n * dist x y) :=
      (forcing_dist _ _).trans ((mul_le_mul_of_nonneg_left (coordinate_growth x y n).1
        (by positivity : 0 ≤ 2 * π)).trans_eq (by ring))
    have hk : c * |height c (T^[n] x) - height c (T^[n] y)| ≤
        |height c (T (T^[n] x)) - height c (T (T^[n] y))| + 4 * π * (lam ^ n * dist x y) := by
      refine le_trans ?_ (add_le_add le_rfl hf)
      rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,
        show c * (height c (T^[n] x) - height c (T^[n] y)) =
          (height c (T (T^[n] x)) - height c (T (T^[n] y))) -
            (ψ (T^[n] x) - ψ (T^[n] y)) by
          rw [invariant_height hc,invariant_height hc]; ring]
      exact abs_sub _ _
    unfold A at hA
    linarith only [hk,congrArg (· * (lam ^ n * dist x y)) hA]

/-- The estimate for the scalar height is uniform over all pairs of base points. -/
theorem height_holder (hc : 1 < c) (hl : c < lam) :
    ∃ C > (0 : ℝ), ∀ x y : X, |height c x - height c y| ≤ C * dist x y ^ exponent c := by
  have hp := zero_lt_one.trans hc
  have hv := zero_lt_one.trans one_lt_lam
  have ht := (exponent_mem hc hl).1
  let B := c⁻¹ * (1 - c⁻¹)⁻¹
  let A := (4 * π) / (lam - c)
  have hB : 0 < B := mul_pos (inv_pos.mpr hp)
    (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)))
  have hA : 0 < A := div_pos (by positivity) (sub_pos.mpr hl)
  refine ⟨c * (B+B+A),by positivity,fun x y => ?_⟩
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with he | hd
  · obtain rfl := dist_eq_zero.mp he.symm
    simp [zero_rpow ht.ne']
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hd (diameter_bound x y) (inv_pos.mpr hv)
    (inv_lt_one_of_one_lt₀ one_lt_lam)
  have hd' : lam ^ n * dist x y ≤ 1 := by
    rw [inv_pow] at hn'
    exact (mul_le_mul_of_nonneg_left hn' (pow_pos hv n).le).trans
      (mul_inv_cancel₀ (pow_ne_zero n hv.ne')).le
  have hu : |height c (T^[n] x) - height c (T^[n] y)| ≤ B+B :=
    (abs_sub _ _).trans (add_le_add (ScalarExample.graph_bound hc bound _)
      (ScalarExample.graph_bound hc bound _))
  have hθ := rpow_le_rpow (pow_pos (inv_pos.mpr hv) (n+1)).le hn.le ht.le
  rw [exponent,ScalarExample.ratio_power hc hl] at hθ
  refine ((le_add_of_nonneg_right (mul_nonneg hA.le hd.le)).trans
    (scaled_pair hc hl x y n)).trans ?_
  calc
    _ ≤ c⁻¹ ^ n * (B+B+A) := mul_le_mul_of_nonneg_left
      (add_le_add hu (mul_le_of_le_one_right hA.le hd')) (by positivity)
    _ = c * (B+B+A) * c⁻¹ ^ (n+1) := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hθ (by positivity)

end
end InvariantGraphs.ExampleCat

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {F : X × Plane ≃ₜ X × Plane} {i : Bool}

/-- Every exponent up to the distinguished ratio works for the whole
section, with the actual metric of the projective plane. -/
theorem graph_holder_of_le (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) {β : ℝ≥0} (hβ : (β : ℝ) ≤ exponent c) :
    ∃ C : ℝ≥0, HolderWith C β (sectionMap i c) := by
  obtain ⟨K,hK,hg⟩ := chart_comparison h
  obtain ⟨B,hB,hb⟩ := height_holder hc hl
  have hK' := zero_lt_one.trans_le hK
  let C : ℝ≥0 := ⟨K * max 1 B,by positivity⟩
  refine ⟨C,fun x y => ?_⟩
  have hdist : dist (sectionMap i c x) (sectionMap i c y) ≤ (C : ℝ) * dist x y ^ (β : ℝ) := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with he | hd
    · obtain rfl := dist_eq_zero.mp he.symm
      rw [dist_self]
      positivity
    have hxy := diameter_bound x y
    refine (hg x y).2.trans ?_
    change _ ≤ K * max 1 B * _
    rw [mul_assoc,Prod.dist_eq]
    refine mul_le_mul_of_nonneg_left ?_ hK'.le
    simp only [chartPoint,sectionMap,coords_embed,dist_axis]
    refine max_le ?_ ((hb x y).trans (mul_le_mul (le_max_right _ _)
      (rpow_le_rpow_of_exponent_ge hd hxy hβ) (by positivity) (by positivity)))
    have hm : dist x y ≤ dist x y ^ (β : ℝ) := by
      simpa using rpow_le_rpow_of_exponent_ge hd hxy (hβ.trans (exponent_mem hc hl).2.le)
    exact hm.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  have he := ENNReal.ofReal_le_ofReal hdist
  rwa [← edist_dist,ENNReal.ofReal_mul C.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg,← edist_dist] at he

/-- Global Hölder continuity at the distinguished exponent. -/
theorem graph_holder (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) :
    ∃ C : ℝ≥0, HolderWith C ⟨exponent c,(exponent_mem hc hl).1.le⟩ (sectionMap i c) :=
  graph_holder_of_le h hc hl le_rfl

end
end LedrappierYoung.CatModel
