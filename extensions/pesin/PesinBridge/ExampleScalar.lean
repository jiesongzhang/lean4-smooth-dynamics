module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Scalar examples from §6

The graph over an expanding eigenline has a cosine forcing after
normalizing the coordinate by twice the frequency. Here the base is
the real eigenline itself, parametrized by t ↦ λt.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace InvariantGraphs.ScalarExample

noncomputable section

variable {X : Type*} {P : X → X} {φ : X → ℝ} {c L : ℝ}

/-- Discounted orbit sum. The invariant graph has an additional factor `-c⁻¹`. -/
def series (P : X → X) (φ : X → ℝ) (c : ℝ) (x : X) : ℝ :=
  ∑' n : ℕ, c⁻¹ ^ n * φ (P^[n] x)

def graph (P : X → X) (φ : X → ℝ) (c : ℝ) (x : X) : ℝ :=
  -c⁻¹ * series P φ c x

theorem majorant (hc : 1 < c) (hφ : ∀ x, |φ x| ≤ 1) (n : ℕ) (x : X) :
    ‖c⁻¹ ^ n * φ (P^[n] x)‖ ≤ c⁻¹ ^ n := by
  have hp : 0 < c := zero_lt_one.trans hc
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < c⁻¹ ^ n)]
  exact mul_le_of_le_one_right (by positivity) (hφ _)

theorem summable (hc : 1 < c) (hφ : ∀ x, |φ x| ≤ 1) (x : X) :
    Summable (fun n : ℕ => c⁻¹ ^ n * φ (P^[n] x)) :=
  Summable.of_norm_bounded
    (summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hc).le)
      (inv_lt_one_of_one_lt₀ hc)) (fun n => majorant hc hφ n x)

theorem continuous_graph [TopologicalSpace X] (hc : 1 < c) (hφ : ∀ x, |φ x| ≤ 1)
    (hP : Continuous P) (h : Continuous φ) : Continuous (graph P φ c) := by
  unfold graph series
  refine continuous_const.mul (continuous_tsum (fun i => ?_) ?_ (majorant hc hφ))
  · exact continuous_const.mul (h.comp (hP.iterate i))
  · exact summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hc).le)
      (inv_lt_one_of_one_lt₀ hc)

theorem invariant (hc : 1 < c) (hφ : ∀ x, |φ x| ≤ 1) (x : X) :
    graph P φ c (P x) = c * graph P φ c x + φ x := by
  have he : series P φ c x = φ x + c⁻¹ * series P φ c (P x) := by
    unfold series
    rw [(summable (P := P) hc hφ x).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, one_mul, Function.iterate_zero_apply]
    congr 1
    refine tsum_congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    ring
  have hp : c ≠ 0 := (zero_lt_one.trans hc).ne'
  unfold graph
  rw [he]
  field_simp
  ring

def expand (L x : ℝ) := L * x

def wave (x : ℝ) := cos (π * x)

def u (L c : ℝ) := graph (expand L) wave c

theorem wave_bound (x : ℝ) : |wave x| ≤ 1 := abs_cos_le_one _

theorem continuous_u (L : ℝ) (hc : 1 < c) : Continuous (u L c) :=
  continuous_graph hc wave_bound (continuous_const.mul continuous_id')
    (continuous_cos.comp (continuous_const.mul continuous_id'))

theorem u_invariant (L : ℝ) (hc : 1 < c) (x : ℝ) :
    u L c (L * x) = c * u L c x + cos (π * x) :=
  invariant (P := expand L) hc wave_bound x

theorem iterate_expand (L x : ℝ) (n : ℕ) : (expand L)^[n] x = L ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    exact (mul_assoc _ _ _).symm

/-- All terms are nonnegative in this difference, and the n-th term
has the maximum possible size. -/
theorem lower (hL : 1 < L) (hc : 1 < c) (n : ℕ) :
    2 * c⁻¹ * c⁻¹ ^ n ≤ u L c (L⁻¹ ^ n) - u L c 0 := by
  have hcp := zero_lt_one.trans hc
  have hLp := zero_lt_one.trans hL
  let y := L⁻¹ ^ n
  have hs := summable (P := expand L) hc wave_bound
  have hd : 2 * c⁻¹ ^ n ≤ series (expand L) wave c 0 - series (expand L) wave c y := by
    unfold series
    rw [← (hs 0).tsum_sub (hs y)]
    refine le_trans ?_ (((hs 0).sub (hs y)).le_tsum n ?_)
    · simp only [iterate_expand, wave, mul_zero, cos_zero, mul_one, y, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero n hLp.ne'), cos_pi]
      linarith
    · intro j _
      simp only [iterate_expand, wave, mul_zero, cos_zero, mul_one]
      exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) (cos_le_one _))
  unfold u graph
  change _ ≤ -c⁻¹ * series (expand L) wave c y - _
  linarith only [mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hcp.le)]

/-- At the origin even a pointwise Lipschitz estimate on a neighbourhood fails. -/
theorem not_lipschitz (hc : 1 < c) (hl : c < L) :
    ¬ ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : ℝ), |u L c y - u L c 0| ≤ C * |y| := by
  rintro ⟨C, h⟩
  have hL := hc.trans hl
  have hLp := zero_lt_one.trans hL
  have hcp := zero_lt_one.trans hc
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hLp).le
    (inv_lt_one_of_one_lt₀ hL)
  have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hcp hLp).le
    ((div_lt_one hLp).mpr hl)).const_mul C
  rw [mul_zero] at hd
  obtain ⟨n, hn, hsmall⟩ := ((ht.eventually h).and
    (hd.eventually_lt_const (show 0 < 2 * c⁻¹ by positivity))).exists
  rw [abs_of_pos (by positivity : 0 < L⁻¹ ^ n)] at hn
  have hu := (lower hL hc n).trans ((le_abs_self _).trans hn)
  have hu' := mul_le_mul_of_nonneg_right hu (show 0 ≤ c ^ n by positivity)
  rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n hcp.ne'), mul_one] at hu'
  apply hsmall.not_ge
  rw [div_eq_mul_inv, mul_pow, mul_comm (c ^ n), ← mul_assoc]
  exact hu'

theorem wave_diff (x y : ℝ) : |wave x - wave y| ≤ π * |x - y| := by
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos pi_pos]

/-- A compensated distance removes the Lipschitz error at each scale. -/
theorem scaled (hc : 1 < c) (hl : c < L) (x y : ℝ) (n : ℕ) :
    |u L c x - u L c y| + π / (L-c) * |x-y| ≤
      c⁻¹ ^ n * (|u L c (L^n*x) - u L c (L^n*y)| + π / (L-c) * |L^n*x-L^n*y|) := by
  have hcp := zero_lt_one.trans hc
  have hLp := hcp.trans hl
  let A := π / (L-c)
  have ha : A * (L-c) = π := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  have hstep (s t : ℝ) :
      |u L c s - u L c t| + A * |s-t| ≤
        c⁻¹ * (|u L c (L*s) - u L c (L*t)| + A * |L*s-L*t|) := by
    rw [le_inv_mul_iff₀ hcp, ← mul_sub L, abs_mul, abs_of_pos hLp]
    have h₁ : c * |u L c s - u L c t| ≤
        |u L c (L*s) - u L c (L*t)| + π * |s-t| := by
      refine le_trans ?_ (add_le_add le_rfl (wave_diff s t))
      rw [← abs_of_pos hcp, ← abs_mul, abs_of_pos hcp,
        show c * (u L c s - u L c t) =
          (u L c (L*s) - u L c (L*t)) - (wave s - wave t) by
            rw [u_invariant L hc, u_invariant L hc]; unfold wave; ring]
      exact abs_sub _ _
    linarith only [h₁, congrArg (· * |s-t|) ha]
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    rw [pow_succ c⁻¹, pow_succ' L, mul_assoc (c⁻¹ ^ n), mul_assoc L _ x, mul_assoc L _ y]
    exact mul_le_mul_of_nonneg_left (hstep _ _) (by positivity)

theorem bounded_u (hc : 1 < c) (L x : ℝ) :
    |u L c x| ≤ c⁻¹ * (1 - c⁻¹)⁻¹ := by
  have hp := zero_lt_one.trans hc
  have hi := inv_lt_one_of_one_lt₀ hc
  have hg := summable_geometric_of_lt_one (inv_pos.mpr hp).le hi
  have hs : Summable (fun n : ℕ => ‖c⁻¹ ^ n * wave ((expand L)^[n] x)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => majorant hc wave_bound n x) hg
  unfold u graph series
  rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hp), ← Real.norm_eq_abs,
    ← tsum_geometric_of_lt_one (inv_pos.mpr hp).le hi]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hp).le
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
    (fun n => majorant hc wave_bound n x) (summable_geometric_of_lt_one (inv_pos.mpr hp).le hi))

theorem ratio_power (hc : 1 < c) (hl : c < L) (n : ℕ) :
    (L⁻¹ ^ n : ℝ) ^ (log c / log L) = c⁻¹ ^ n := by
  have hL := hc.trans hl
  have hLp := zero_lt_one.trans hL
  have hcp := zero_lt_one.trans hc
  rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hLp).le, mul_comm,
    Real.rpow_mul (inv_pos.mpr hLp).le, Real.rpow_natCast, Real.inv_rpow hLp.le,
    Real.rpow_def_of_pos hLp, mul_div_cancel₀ _ (log_pos hL).ne', exp_log hcp]

/-- The sharp local Hölder bound is uniform in the centre. -/
theorem holder (hc : 1 < c) (hl : c < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |x-y| ≤ 1 →
      |u L c x - u L c y| ≤ C * |x-y| ^ (log c / log L) := by
  have hcp := zero_lt_one.trans hc
  have hL := hc.trans hl
  have hp := zero_lt_one.trans hL
  have ht := div_pos (log_pos hc) (log_pos hL)
  let B := c⁻¹ * (1 - c⁻¹)⁻¹
  let A := π / (L-c)
  have hB : 0 < B := mul_pos (inv_pos.mpr hcp)
    (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)))
  have hA : 0 < A := div_pos pi_pos (sub_pos.mpr hl)
  refine ⟨c * (B+B+A), by positivity, ?_⟩
  intro x y hxy
  rcases (abs_nonneg (x-y)).eq_or_lt with he | hd
  · have h := sub_eq_zero.mp (abs_eq_zero.mp he.symm)
    subst y
    simp [zero_rpow ht.ne']
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hd hxy (inv_pos.mpr hp)
    (inv_lt_one_of_one_lt₀ hL)
  have hd' : |L^n*x-L^n*y| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hp n)]
    rw [inv_pow] at hn'
    exact (mul_le_mul_of_nonneg_left hn' (pow_pos hp n).le).trans
      (mul_inv_cancel₀ (pow_ne_zero n hp.ne')).le
  have hu : |u L c (L^n*x) - u L c (L^n*y)| ≤ B+B :=
    (abs_sub _ _).trans (add_le_add (bounded_u hc _ _) (bounded_u hc _ _))
  have hθ := rpow_le_rpow (pow_pos (inv_pos.mpr hp) (n+1)).le hn.le ht.le
  rw [ratio_power hc hl] at hθ
  refine ((le_add_of_nonneg_right (mul_nonneg hA.le hd.le)).trans
    (scaled hc hl x y n)).trans ?_
  calc
    _ ≤ c⁻¹ ^ n * (B+B+A) := mul_le_mul_of_nonneg_left
      (add_le_add hu (mul_le_of_le_one_right hA.le hd')) (by positivity)
    _ = c * (B+B+A) * c⁻¹ ^ (n+1) := by
      rw [pow_succ]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hθ (by positivity)

end
end InvariantGraphs.ScalarExample
