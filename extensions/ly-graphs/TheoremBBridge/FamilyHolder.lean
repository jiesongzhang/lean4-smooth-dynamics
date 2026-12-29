import TheoremBBridge.FamilyHolderGrowth
import TheoremBBridge.FamilyPower
import TheoremBBridge.ExampleHolder

/-!
# Hölder regularity on the whole torus

If the forcing differences at time n grow at most as L^n times the
initial distance, then the scalar invariant graph is Hölder of exponent
log c / log L. The proof selects the last iterate at which the upper bound
for the displacement is at most one. The resulting constants work for
arbitrary pairs of base points and both choices of the projective axis.
-/

open Real InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open LedrappierYoung.CatModel
open scoped NNReal

namespace LedrappierYoung.Fourier
noncomputable section

variable {c L C : ℝ}

section Scalar

variable {Y : Type} [MetricSpace Y] {P : Y → Y} {φ g : Y → ℝ}

private theorem scaled_displacement (hc : 1 < c) (hl : c < L)
    (he : ∀ z, g (P z) = c * g z + φ z) (x y : Y)
    (h : ∀ n : ℕ, |φ (P^[n] x) - φ (P^[n] y)| ≤ C * (L ^ n * dist x y)) (n : ℕ) :
    |g x - g y| + C / (L - c) * dist x y ≤
      c⁻¹ ^ n * (|g (P^[n] x) - g (P^[n] y)| + C / (L - c) * (L ^ n * dist x y)) := by
  have hp := zero_lt_one.trans hc
  have hA : C / (L - c) * (L - c) = C := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    rw [pow_succ c⁻¹,pow_succ' L,mul_assoc (c⁻¹ ^ n),mul_assoc L,
      Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_inv_mul_iff₀ hp]
    have hk : c * |g (P^[n] x) - g (P^[n] y)| ≤
        |g (P (P^[n] x)) - g (P (P^[n] y))| + C * (L ^ n * dist x y) := by
      refine le_trans ?_ (add_le_add le_rfl (h n))
      rw [← abs_of_pos hp,← abs_mul,
        show c * (g (P^[n] x) - g (P^[n] y)) =
          (g (P (P^[n] x)) - g (P (P^[n] y))) - (φ (P^[n] x) - φ (P^[n] y)) by
          rw [he,he]; ring]
      exact abs_sub _ _
    linarith only [hk,congrArg (· * (L ^ n * dist x y)) hA]

/-- The full critical exponent follows from an iterate bound with
a prefactor independent of n, even when P is not L-Lipschitz. -/
theorem scalar_holder_of_growth (hc : 1 < c) (hl : c < L)
    (heq : ∀ z, g (P z) = c * g z + φ z)
    {B : ℝ} (hB : 0 < B) (hb : ∀ y, |g y| ≤ B) (hC : 0 < C)
    (h : ∀ (x y : Y) (n : ℕ), |φ (P^[n] x) - φ (P^[n] y)| ≤ C * (L ^ n * dist x y)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Y,
      |g x - g y| ≤
        K * dist x y ^ (log c / log L) := by
  have hp := zero_lt_one.trans hc
  have hv := hp.trans hl
  have ht := div_pos (log_pos hc) (log_pos (hc.trans hl))
  let A := C / (L - c)
  have hA : 0 < A := div_pos hC (sub_pos.mpr hl)
  refine ⟨c * (B+B+A),by positivity,fun x y => ?_⟩
  have hu (u v : Y) :
      |g u - g v| ≤ B+B :=
    (abs_sub _ _).trans (add_le_add (hb u) (hb v))
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with he | hd
  · obtain rfl := dist_eq_zero.mp he.symm
    simp [zero_rpow ht.ne']
  by_cases hr : dist x y ≤ 1
  · obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hd hr (inv_pos.mpr hv)
      (inv_lt_one_of_one_lt₀ (hc.trans hl))
    have hd' : L ^ n * dist x y ≤ 1 := by
      rw [inv_pow] at hn'
      exact (mul_le_mul_of_nonneg_left hn' (pow_pos hv n).le).trans
        (mul_inv_cancel₀ (pow_ne_zero n hv.ne')).le
    have hθ := rpow_le_rpow (pow_pos (inv_pos.mpr hv) (n+1)).le hn.le ht.le
    rw [ScalarExample.ratio_power hc hl] at hθ
    refine ((le_add_of_nonneg_right (mul_nonneg hA.le hd.le)).trans
      (scaled_displacement hc hl heq x y (h x y) n)).trans ?_
    calc
      _ ≤ c⁻¹ ^ n * (B+B+A) := mul_le_mul_of_nonneg_left
        (add_le_add (hu _ _) (mul_le_of_le_one_right hA.le hd')) (by positivity)
      _ = c * (B+B+A) * c⁻¹ ^ (n+1) := by rw [pow_succ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hθ (by positivity)
  refine (hu x y).trans ?_
  calc
    B+B ≤ B+B+A := le_add_of_nonneg_right hA.le
    _ ≤ c * (B+B+A) := le_mul_of_one_le_left (by positivity) hc.le
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (one_le_rpow (lt_of_not_ge hr).le ht.le)

end Scalar

/-- The optimal Hölder upper bound for the scalar graph over the whole torus. -/
theorem value_holder (d : Data) (hc : 1 < c) (hl : c < d.l) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y, |value d c x - value d c y| ≤ K * dist x y ^ ratio d c := by
  obtain ⟨C,hC,h⟩ := forcing_iterate_bound d
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := value d c) (continuous_value d hc).continuousOn
  have hb (x : X) : |value d c x| ≤ max 1 B :=
    (Real.norm_eq_abs _).symm.trans_le ((hB x (Set.mem_univ _)).trans (le_max_right _ _))
  exact scalar_holder_of_growth hc hl (val_invariant d hc)
    (lt_max_of_lt_left zero_lt_one) hb hC h

/-- The projective graph is globally Hölder at every exponent up to the
critical ratio in the actual product metric. -/
theorem lift_holder_of_le (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l)
    {β : ℝ≥0} (hβ : (β : ℝ) ≤ ratio d c) :
    ∃ C : ℝ≥0, HolderWith C β (lift d i c) := by
  obtain ⟨K,hK,hg⟩ := patch d i hc
  obtain ⟨B,hB,hb⟩ := value_holder d hc hl
  have hK' := zero_lt_one.trans_le hK
  let C : ℝ≥0 := ⟨max 1 (K * B),by positivity⟩
  refine ⟨C,fun x y => ?_⟩
  have hdist : dist (lift d i c x) (lift d i c y) ≤ (C : ℝ) * dist x y ^ (β : ℝ) := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with he | hd
    · obtain rfl := dist_eq_zero.mp he.symm
      rw [dist_self]
      positivity
    have hxy := diameter_bound x y
    refine (hg x y).2.trans (max_le ?_ ?_)
    · have hm : dist x y ≤ dist x y ^ (β : ℝ) := by
        simpa using rpow_le_rpow_of_exponent_ge hd hxy (hβ.trans (ratio_mem d hc hl).2.le)
      exact hm.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    refine (mul_le_mul_of_nonneg_left (hb x y) hK'.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_max_right _ _) (rpow_le_rpow_of_exponent_ge hd hxy hβ)
      (by positivity) (by positivity)
  have he := ENNReal.ofReal_le_ofReal hdist
  rwa [← edist_dist,ENNReal.ofReal_mul C.coe_nonneg,ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg β.coe_nonneg,← edist_dist] at he

theorem lift_holder (d : Data) (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    ∃ C : ℝ≥0, HolderWith C ⟨ratio d c,(ratio_mem d hc hl).1.le⟩ (lift d i c) :=
  lift_holder_of_le d i hc hl le_rfl

end
end LedrappierYoung.Fourier
