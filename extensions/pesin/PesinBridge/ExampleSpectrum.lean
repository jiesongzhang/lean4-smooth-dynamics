module

public import PesinBridge.ExampleSpectrumDefs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity

/-!
# Exact vertical spectrum for any sequence of affine translations

The derivative computation takes place in the affine chart containing
both invariant graphs. All finite-time derivatives and the rate of
every nonzero vector are independent of the translation sequence.
-/

@[expose] public section

open Filter Topology Real

namespace InvariantGraphs.ExampleVertical

noncomputable section

/-- Linear part of a single fiber step. -/
def diagonal (a b : ℝ) : V →L[ℝ] V :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem diagonal_apply (a b : ℝ) (v : V) :
    diagonal a b v = (a * v.1, b * v.2) := rfl

theorem step_deriv (a b : ℝ) (p x : V) :
    HasFDerivAt (step a b p) (diagonal a b) x :=
  (diagonal a b).hasFDerivAt.add_const p

/-- Chain rule in the fiber for any prescribed forcing sequence. -/
theorem iterate_deriv (a b : ℝ) (p : ℕ → V) (x : V) (n : ℕ) :
    HasFDerivAt (iterate a b p n) (diagonal (a^n) (b^n)) x := by
  induction n with
  | zero =>
    have he : diagonal (a^0) (b^0) = ContinuousLinearMap.id ℝ V := by
      exact ContinuousLinearMap.ext fun v => by simp [diagonal_apply]
    rw [he, iterate]
    exact hasFDerivAt_id x
  | succ n ih =>
    have he : diagonal (a^(n+1)) (b^(n+1)) =
        (diagonal a b).comp (diagonal (a^n) (b^n)) := by
      exact ContinuousLinearMap.ext fun v => by simp [diagonal_apply, pow_succ', mul_assoc]
    rw [he, iterate]
    exact (step_deriv a b (p n) _).comp x ih

theorem iterate_fderiv (a b : ℝ) (p : ℕ → V) (x v : V) (n : ℕ) :
    fderiv ℝ (iterate a b p n) x v = (a^n * v.1, b^n * v.2) := by
  rw [(iterate_deriv a b p x n).fderiv, diagonal_apply]

variable {a b : ℝ}

private theorem exp_limit (ha : 0 < a) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log (a^n * z)) atTop (𝓝 (log a)) := by
  have h : Tendsto (fun n : ℕ => log a + (n : ℝ)⁻¹ * log z) atTop (𝓝 (log a)) := by
    simpa only [Pi.inv_apply, zero_mul, add_zero] using
      ((tendsto_natCast_atTop_atTop.inv_tendsto_atTop (𝕜 := ℝ)).mul_const (log z)).const_add (log a)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [log_mul (pow_pos ha n).ne' hz.ne', log_pow, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]

/-- A nonzero vector in the first coordinate has exponent log a. -/
theorem rate_fst (ha : 0 < a) (b : ℝ) (p : ℕ → V) (x v : V)
    (h₁ : v.1 ≠ 0) (h₂ : v.2 = 0) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log ‖fderiv ℝ (iterate a b p n) x v‖)
      atTop (𝓝 (log a)) := by
  refine (exp_limit ha (abs_pos.mpr h₁)).congr fun n => ?_
  rw [iterate_fderiv, Prod.norm_def, Real.norm_eq_abs, h₂, mul_zero, norm_zero,
    max_eq_left (abs_nonneg _), abs_mul, abs_of_pos (pow_pos ha n)]

/-- Every vector with nonzero second coordinate has exponent log b. -/
theorem rate_snd (ha : 0 < a) (hab : a < b) (p : ℕ → V) (x v : V) (h₂ : v.2 ≠ 0) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * log ‖fderiv ℝ (iterate a b p n) x v‖)
      atTop (𝓝 (log b)) := by
  have hb := ha.trans hab
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos ha hb).le
    ((div_lt_one hb).mpr hab)).mul_const |v.1|
  rw [zero_mul] at hlim
  refine (exp_limit hb (abs_pos.mpr h₂)).congr' ?_
  filter_upwards [hlim.eventually_le_const (abs_pos.mpr h₂)] with n hn
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀' (pow_pos hb n)] at hn
  rw [iterate_fderiv, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul (b^n), abs_of_pos (pow_pos ha n), abs_of_pos (pow_pos hb n), max_eq_right hn]

/-- Both rates occur at every affine point and there are no other rates. -/
theorem rates_eq (ha : 1 < a) (hab : a < b) (forcing : ℕ → V) (x : V) :
    rates a b forcing x = {Real.log a, Real.log b} := by
  have hp := zero_lt_one.trans ha
  ext r
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, hr⟩
    by_cases h : v.2 = 0
    · have h₁ : v.1 ≠ 0 := fun h' => hv (Prod.ext h' h)
      exact .inl (tendsto_nhds_unique hr (rate_fst hp b forcing x v h₁ h))
    · exact .inr (tendsto_nhds_unique hr (rate_snd hp hab forcing x v h))
  · rintro (rfl | rfl)
    · exact ⟨(1,0), by simp, rate_fst hp b forcing x (1,0) one_ne_zero rfl⟩
    · exact ⟨(0,1), by simp, rate_snd hp hab forcing x (0,1) one_ne_zero⟩

end

end InvariantGraphs.ExampleVertical
