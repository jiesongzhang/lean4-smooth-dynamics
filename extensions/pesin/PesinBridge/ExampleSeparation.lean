import PesinBridge.ExampleRecurrence
import PesinBridge.ExampleUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Failure of fast saturation at every center in the scalar example

A lower oscillation bound with exponent less than one supplies a
positive excess above the critical slope L/(a-c) on arbitrarily
short segments, uniformly over all centers. A single partner then
gives separation along the whole backward orbit of the center.
-/

open Real Filter
open scoped Topology

namespace InvariantGraphs

variable {X : Type*} {T : X ≃ X} {E : ℝ → X → X} {u ψ : X → ℝ} {c a L : ℝ}

/-- A translation on the expanding line at time zero corresponds to
translation by the contracted parameter at every past time. -/
theorem inverse_iterate_action (ha : 0 < a)
    (hE : ∀ t x, T (E t x) = E (a*t) (T x)) (n : ℕ) (t : ℝ) (x : X) :
    T.symm^[n] (E t x) = E (a⁻¹ ^ n * t) (T.symm^[n] x) := by
  have hi : Function.LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
  apply T.injective.iterate n
  rw [hi.iterate n _, ScalarExample.iterate_action hE, hi.iterate n _, ← mul_assoc, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero n ha.ne'), one_mul]

theorem scalar_excess_backward (hc : 1 < c) (ha : c < a)
    (hE : ∀ t x, T (E t x) = E (a*t) (T x)) (hu : ∀ x, u (T x) = c * u x + ψ x)
    (hψ : ∀ t x, |ψ (E t x) - ψ x| ≤ L * |t|) (hL : 0 ≤ L) (x : X) (t : ℝ)
    (n : ℕ) :
    (|u (E t x) - u x| - L / (a-c) * |t|) * c⁻¹ ^ n ≤
      |u (T.symm^[n] (E t x)) - u (T.symm^[n] x)| := by
  have hcp := zero_lt_one.trans hc
  have hap := hcp.trans ha
  have hi : Function.LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
  have hh := scalar_excess hc ha hE hu hψ (T.symm^[n] x) (a⁻¹^n*t) n
  rw [hi.iterate n _, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero n hap.ne'),
    one_mul] at hh
  rw [inverse_iterate_action hap hE, inv_pow a, inv_pow c, ← div_eq_mul_inv,
    div_le_iff₀' (pow_pos hcp n)]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (div_nonneg hL (sub_pos.mpr ha).le) (abs_nonneg _)))
    (pow_pos hcp _).le)

/-- Uniformity of b is in the center, with the radius fixed.
The chosen translation does not depend on n. -/
theorem scalar_backward_separation (hc : 1 < c) (ha : c < a)
    (hE : ∀ t x, T (E t x) = E (a*t) (T x)) (hu : ∀ x, u (T x) = c * u x + ψ x)
    (hψ : ∀ t x, |ψ (E t x) - ψ x| ≤ L * |t|) (hL : 0 ≤ L)
    (hlo : ∃ K > (0:ℝ), ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ t : ℝ,
      |t| < r ∧ K * r ^ (log c / log a) ≤ |u (E t x) - u x|)
    (r : ℝ) (hr : 0 < r) :
    ∃ b > (0:ℝ), ∀ x, ∃ t, |t| < r ∧ ∀ n : ℕ,
      b * c⁻¹ ^ n ≤ |u (T.symm^[n] (E t x)) - u (T.symm^[n] x)| := by
  obtain ⟨K,hK,hl⟩ := hlo
  have hcp := zero_lt_one.trans hc
  have hp : log c / log a < 1 :=
    (div_lt_one (log_pos (hc.trans ha))).mpr (log_lt_log hcp ha)
  let B := L / (a-c)
  have hB : 0 ≤ B := div_nonneg hL (sub_pos.mpr ha).le
  have hbig := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hp)).eventually
    (eventually_gt_atTop (B/K))
  obtain ⟨ρ,hρ,hρ'⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Set.Ioo 0 (min r 1) from
    Ioo_mem_nhdsGT (lt_min hr zero_lt_one)).and hbig).exists
  have hpos : B * ρ < K * ρ ^ (log c / log a) := by
    rw [Real.rpow_sub hρ.1, Real.rpow_one, div_lt_div_iff₀ hK hρ.1] at hρ'
    rwa [mul_comm K]
  refine ⟨_,sub_pos.mpr hpos,?_⟩
  intro x
  obtain ⟨t,ht,hsep⟩ := hl x ρ hρ.1 (lt_min_iff.mp hρ.2).2.le
  refine ⟨t,ht.trans (lt_min_iff.mp hρ.2).1,?_⟩
  intro n
  exact (mul_le_mul_of_nonneg_right
    (sub_le_sub hsep (mul_le_mul_of_nonneg_left ht.le hB)) (by positivity : 0 ≤ c⁻¹ ^ n)).trans
      (scalar_excess_backward hc ha hE hu hψ hL x t n)

/-- The same partner rules out every strictly faster exponential tracking
estimate, even with the prefactor and starting time left arbitrary. -/
theorem scalar_no_fast {b : ℝ} {x y : X} (hc : 0 < c) (hb : 0 < b)
    (hsep : ∀ n : ℕ, b * c⁻¹ ^ n ≤ |u (T.symm^[n] y) - u (T.symm^[n] x)|)
    (s : ℝ) (hs : log c < s) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * exp (-s * n) < |u (T.symm^[n] y) - u (T.symm^[n] x)| := by
  have hlim := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hs))
  filter_upwards [hlim.eventually (eventually_gt_atTop (C/b))] with n hn
  have h₁ := (div_lt_iff₀' hb).mp hn
  refine (mul_lt_mul_of_pos_right h₁ (exp_pos (-s * n))).trans_le ?_
  have he : exp ((s - log c) * n) * exp (-s * n) = c⁻¹ ^ n := by
    rw [← exp_add, show (s - log c) * n + -s * n = -((n:ℝ) * log c) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log hc, inv_pow]
  simp only [Function.comp_apply, mul_assoc, he]
  exact hsep n

end InvariantGraphs
