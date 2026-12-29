import PesinBridge.ExampleScalar

/-!
# The sharp uniform upper exponent on an expanding direction

Only the covariance of the parameter translations and a uniform bound
on the forcing and its increments are needed. No topology on the base
is required. At a fixed point carrying a cosine forcing, restriction of
the series to the expanding direction recovers the real line example.
-/

open Real Filter
open scoped Topology

namespace InvariantGraphs.ScalarExample

variable {X : Type*} {T : X ≃ X} {E : ℝ → X → X} {ψ : X → ℝ} {c a L : ℝ}

theorem iterate_action (hT : ∀ t x, T (E t x) = E (a*t) (T x)) (n : ℕ) (t : ℝ) (x : X) :
    T^[n] (E t x) = E (a^n*t) (T^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hT, pow_succ', mul_assoc]

theorem graph_eq_u [Zero X] (hT : ∀ t x, T (E t x) = E (a*t) (T x))
    (h0 : T 0 = 0) (hw : ∀ t, ψ (E t 0) = wave t) (t : ℝ) :
    graph T ψ c (E t 0) = u a c t := by
  unfold u graph series
  congr 1
  apply tsum_congr
  intro n
  rw [iterate_action hT, Function.iterate_fixed h0, hw, iterate_expand]

/-- The witness for failure of the Lipschitz threshold on one orbit
does not depend on an ambient choice of coordinates. -/
theorem graph_witness [Zero X] (hc : 1 < c) (ha : c < a)
    (hT : ∀ t x, T (E t x) = E (a*t) (T x)) (h0 : T 0 = 0)
    (hw : ∀ t, ψ (E t 0) = wave t) (he : E 0 0 = 0) (L : ℝ) :
    ∃ δ : ℝ, L / (a-c) * |δ| < |graph T ψ c (E δ 0) - graph T ψ c 0| := by
  by_contra! h
  apply not_lipschitz hc ha
  refine ⟨L / (a-c),Eventually.of_forall fun δ => ?_⟩
  have hg := graph_eq_u (c := c) hT h0 hw 0
  rw [he] at hg
  simpa only [graph_eq_u hT h0 hw,hg] using h δ

theorem graph_bound (hc : 1 < c) (hψ : ∀ x, |ψ x| ≤ 1) (x : X) :
    |graph T ψ c x| ≤ c⁻¹ * (1 - c⁻¹)⁻¹ := by
  have hp := zero_lt_one.trans hc
  have hi := inv_lt_one_of_one_lt₀ hc
  have hg := summable_geometric_of_lt_one (inv_pos.mpr hp).le hi
  have hs : Summable (fun n : ℕ => ‖c⁻¹ ^ n * ψ (T^[n] x)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => majorant hc hψ n x) hg
  unfold graph series
  rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hp), ← Real.norm_eq_abs,
    ← tsum_geometric_of_lt_one (inv_pos.mpr hp).le hi]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hp).le
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => majorant hc hψ n x) hg)

/-- Add the linear error term at the initial scale so that it telescopes
under the invariance equation. -/
theorem graph_scaled (hc : 1 < c) (ha : c < a)
    (hT : ∀ t x, T (E t x) = E (a*t) (T x)) (hψ : ∀ x, |ψ x| ≤ 1)
    (hd : ∀ t x, |ψ (E t x)-ψ x| ≤ L * |t|) (t : ℝ) (x : X) (n : ℕ) :
    |graph T ψ c (E t x) - graph T ψ c x| + L / (a-c) * |t| ≤
      c⁻¹ ^ n * (|graph T ψ c (E (a^n*t) (T^[n] x)) - graph T ψ c (T^[n] x)| +
        L / (a-c) * |a^n*t|) := by
  have hcp := zero_lt_one.trans hc
  have hap := hcp.trans ha
  let A := L / (a-c)
  have hA : A * (a-c) = L := div_mul_cancel₀ _ (sub_pos.mpr ha).ne'
  have hstep (s : ℝ) (z : X) :
      |graph T ψ c (E s z) - graph T ψ c z| + A * |s| ≤
        c⁻¹ * (|graph T ψ c (E (a*s) (T z)) - graph T ψ c (T z)| + A * |a*s|) := by
    rw [le_inv_mul_iff₀ hcp, abs_mul, abs_of_pos hap]
    have h₁ : c * |graph T ψ c (E s z) - graph T ψ c z| ≤
        |graph T ψ c (E (a*s) (T z)) - graph T ψ c (T z)| + L * |s| := by
      refine le_trans ?_ (add_le_add le_rfl (hd s z))
      rw [← abs_of_pos hcp, ← abs_mul, abs_of_pos hcp,
        show c * (graph T ψ c (E s z) - graph T ψ c z) =
          (graph T ψ c (E (a*s) (T z)) - graph T ψ c (T z)) - (ψ (E s z) - ψ z) by
            rw [← hT, invariant hc hψ, invariant hc hψ]; ring]
      exact abs_sub _ _
    linarith only [h₁, congrArg (· * |s|) hA]
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    rw [pow_succ c⁻¹, pow_succ' a, mul_assoc (c⁻¹ ^ n), mul_assoc a _ t, Function.iterate_succ_apply']
    exact mul_le_mul_of_nonneg_left (hstep _ _) (by positivity)

theorem graph_holder (hc : 1 < c) (ha : c < a)
    (hT : ∀ t x, T (E t x) = E (a*t) (T x)) (hψ : ∀ x, |ψ x| ≤ 1)
    (hd : ∀ t x, |ψ (E t x)-ψ x| ≤ L * |t|) (hL : 0 ≤ L) :
    ∃ C > (0:ℝ), ∀ t x,
      |graph T ψ c (E t x) - graph T ψ c x| ≤ C * |t| ^ (Real.log c / Real.log a) := by
  have hcp := zero_lt_one.trans hc
  have ha₁ := hc.trans ha
  have hp := zero_lt_one.trans ha₁
  have hθ := div_pos (log_pos hc) (log_pos ha₁)
  let B := c⁻¹ * (1 - c⁻¹)⁻¹
  let A := L / (a-c)
  have hB : 0 < B := mul_pos (inv_pos.mpr hcp)
    (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)))
  have hA : 0 ≤ A := div_nonneg hL (sub_pos.mpr ha).le
  refine ⟨c * (B+B+A), by positivity, ?_⟩
  intro t x
  have bound (s : ℝ) (z : X) : |graph T ψ c (E s z) - graph T ψ c z| ≤ B+B :=
    (abs_sub _ _).trans (add_le_add (graph_bound hc hψ _) (graph_bound hc hψ _))
  rcases (abs_nonneg t).eq_or_lt with he | ht
  · have hz : graph T ψ c (E t x) = graph T ψ c x := by
      unfold graph series
      congr 1
      apply tsum_congr
      intro n
      rw [iterate_action hT]
      have hh := hd (a^n*t) (T^[n] x)
      rw [abs_mul,← he,mul_zero,mul_zero] at hh
      rw [sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))]
    rw [hz,sub_self,abs_zero,← he,zero_rpow hθ.ne',mul_zero]
  rcases le_total |t| 1 with ht' | ht'
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one ht ht' (inv_pos.mpr hp)
      (inv_lt_one_of_one_lt₀ ha₁)
    have hd' : |a^n*t| ≤ 1 := by
      rw [abs_mul, abs_of_pos (pow_pos hp n)]
      rw [inv_pow] at hn'
      exact (mul_le_mul_of_nonneg_left hn' (pow_pos hp n).le).trans
        (mul_inv_cancel₀ (pow_ne_zero n hp.ne')).le
    have hpow := rpow_le_rpow (pow_pos (inv_pos.mpr hp) (n+1)).le hn.le hθ.le
    rw [ratio_power hc ha] at hpow
    refine ((le_add_of_nonneg_right (mul_nonneg hA ht.le)).trans
      (graph_scaled hc ha hT hψ hd t x n)).trans ?_
    calc
      _ ≤ c⁻¹ ^ n * (B+B+A) := mul_le_mul_of_nonneg_left
        (add_le_add (bound _ _) (mul_le_of_le_one_right hA hd')) (by positivity)
      _ = c * (B+B+A) * c⁻¹ ^ (n+1) := by rw [pow_succ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  · exact (bound t x).trans (((le_add_of_nonneg_right hA).trans
      (le_mul_of_one_le_left (by positivity) hc.le)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_rpow ht' hθ.le)))

end InvariantGraphs.ScalarExample
