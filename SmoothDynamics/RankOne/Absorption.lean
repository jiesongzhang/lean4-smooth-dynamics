/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Absorption of lower-order terms in a contracting chain

This file proves the numerical part of Lemma 2.1 of *Rank-one factors and global
rigidity of Anosov actions*. The interpolation and chain rule estimates on the
derivatives are inputs. The proof handles a real sublinear exponent and removes
all dependence on the period or on the prefactor in a growth estimate.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

/-- In a term with several differentiated factors, positive Hölder regularity
compensates for the possible equality of the sum of their orders with `r`.
A term of total order strictly less than `r` also works for `θ = 0`. -/
theorem interpolation_exponents_lt_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (order : ι → ℝ) {r θ : ℝ} (hθ : 0 ≤ θ) (hθr : θ < r)
    (htotal : ∑ i ∈ s, order i ≤ r)
    (hgap : (∑ i ∈ s, order i) < r ∨ (1 < s.card ∧ 0 < θ)) :
    ∑ i ∈ s, (order i - θ) / (r - θ) < 1 := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    div_lt_one (sub_pos.mpr hθr)]
  rcases hgap with h | ⟨hcard, hpos⟩
  · have hc : 1 ≤ s.card := Finset.card_pos.mpr hs
    have hc' : (1 : ℝ) ≤ s.card := by exact_mod_cast hc
    linarith only [h, mul_le_mul_of_nonneg_right hc' hθ]
  · have hc' : (1 : ℝ) < s.card := by exact_mod_cast hcard
    linarith only [htotal, mul_lt_mul_of_pos_right hc' hpos]

/-- The constant term for the affine comparison of slope `1/2`. -/
noncomputable def absorptionOffset (C η : ℝ) : ℝ :=
  1 / 4 + C * (4 * C) ^ (1 - η)⁻¹

theorem absorptionOffset_nonneg {C : ℝ} (hC : 0 ≤ C) (η : ℝ) :
    0 ≤ absorptionOffset C η := by
  unfold absorptionOffset
  positivity

/-- Absorb the real-power remainder. The large-argument estimate uses
`(1 + x) ^ (1 - η) ≥ 4 * C`, and the small-argument estimate is uniform. -/
theorem absorption_step {C η x : ℝ} (hC : 0 ≤ C) (hη : η < 1) (hx : 0 ≤ x) :
    x / 4 + C * (1 + x) ^ η ≤ x / 2 + absorptionOffset C η := by
  have hb : 1 ≤ 1 + x := by linarith
  have hp : 0 < 1 + x := by linarith
  have hc : 0 ≤ 4 * C := by positivity
  unfold absorptionOffset
  rcases le_total ((4 * C) ^ (1 - η)⁻¹) (1 + x) with h | h
  · have ht := (Real.rpow_inv_le_iff_of_pos hc hp.le (sub_pos.mpr hη)).mp h
    have hm := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hp.le η)
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one] at hm
    have hoff := mul_nonneg hC (Real.rpow_nonneg hc (1 - η)⁻¹)
    linarith only [hm, hoff]
  · have ht := (Real.rpow_le_self_of_one_le hb hη.le).trans h
    linarith only [hx, mul_le_mul_of_nonneg_left ht hC]

variable {ι : Type*} {f : ι → ι} {a : ι → ℝ} {C η D : ℝ}

/-- A chain may have a different prefactor for each starting point and rate. -/
def SubexponentialChain (f : ι → ι) (a : ι → ℝ) (i : ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n : ℕ, a (f^[n] i) ≤ M * Real.exp (ε * n)

/-- Any excess above the fixed point of the affine comparison doubles along
the chain. This estimate applies at each finite time. -/
theorem absorption_excess (hstep : ∀ i, a i ≤ a (f i) / 2 + D) (i : ι) (n : ℕ) :
    2 ^ n * (a i - 2 * D) ≤ a (f^[n] i) - 2 * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply']
    linarith only [ih, hstep (f^[n] i)]

/-- For subexponential chains a positive initial excess is impossible. -/
theorem affine_chain_bound (hD : 0 ≤ D) (hstep : ∀ i, a i ≤ a (f i) / 2 + D)
    {i : ι} (hgrowth : SubexponentialChain f a i) : a i ≤ 2 * D := by
  refine le_of_not_gt ?_
  intro h
  have hp : 0 < a i - 2 * D := sub_pos.mpr h
  obtain ⟨M, hM⟩ := hgrowth (Real.log (3 / 2)) (Real.log_pos (by norm_num))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / (a i - 2 * D))
    (by norm_num : (1 : ℝ) < 2 / (3 / 2))
  have hlt := (div_lt_iff₀ hp).mp hn
  rw [div_pow, div_mul_eq_mul_div] at hlt
  have hlarge := (lt_div_iff₀ (by positivity : (0 : ℝ) < (3 / 2) ^ n)).mp hlt
  have hsmall := hM n
  rw [mul_comm (Real.log (3 / 2)), Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hsmall
  linarith only [hlarge, absorption_excess hstep i n, hsmall, hD]

/-- Uniform bound from the nonlinear recurrence of Lemma 2.1. Only the chain
through the point under consideration needs a growth estimate. -/
theorem subexponential_absorption (hC : 0 ≤ C) (hη : η < 1)
    (ha : ∀ i, 0 ≤ a i)
    (hstep : ∀ i, a i ≤ a (f i) / 4 + C * (1 + a (f i)) ^ η)
    {i : ι} (hgrowth : SubexponentialChain f a i) :
    a i ≤ 2 * absorptionOffset C η :=
  affine_chain_bound (f := f) (a := a) (absorptionOffset_nonneg hC η)
    (fun j => (hstep j).trans (absorption_step hC hη (ha (f j)))) hgrowth

/-- At a periodic point one can compare at the return time directly, with
the same bound for all positive periods. -/
theorem periodic_absorption (hC : 0 ≤ C) (hη : η < 1)
    (ha : ∀ i, 0 ≤ a i)
    (hstep : ∀ i, a i ≤ a (f i) / 4 + C * (1 + a (f i)) ^ η)
    {i : ι} {p : ℕ} (hp : 0 < p) (hreturn : f^[p] i = i) :
    a i ≤ 2 * absorptionOffset C η := by
  have hbound := absorption_excess (a := a) (f := f)
    (fun j => (hstep j).trans (absorption_step hC hη (ha (f j)))) i p
  rw [hreturn] at hbound
  refine le_of_not_gt ?_
  intro h
  have hpow : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) hp.ne'
  exact hbound.not_gt (lt_mul_of_one_lt_left (sub_pos.mpr h) hpow)

end SmoothDynamics.RankOne
