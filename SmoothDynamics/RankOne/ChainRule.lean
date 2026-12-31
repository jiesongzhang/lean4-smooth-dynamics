/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Absorption
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Products and sums in the absorption estimate

A term in the chain rule contributes a product of lower-order derivative
bounds. We reduce an entire finite sum of such products to a single
sublinear power, retaining the distinction between a single differentiated
factor and several factors.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

/-- Individual interpolation bounds multiply, with the exponents adding. -/
theorem interpolation_product_bound {κ : Type*} (t : Finset κ) (b c e : κ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) (hb : ∀ k ∈ t, 0 ≤ b k)
    (hbound : ∀ k ∈ t, b k ≤ c k * (1 + x) ^ e k) :
    ∏ k ∈ t, b k ≤ (∏ k ∈ t, c k) * (1 + x) ^ (∑ k ∈ t, e k) := by
  have hp : 0 < 1 + x := by linarith
  rw [Real.rpow_sum_of_pos hp, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ hb hbound

/-- Uniform absorption directly from a finite chain rule estimate. The terms are
indexed by `j ∈ s` and their factors by `k ∈ t j`. A product with no factors
represents an additive error. The bound is chosen before the successor map,
the top-order norms `a` and the lower-order norms `b`. -/
theorem chain_rule_absorption (I : Type*) {τ κ : Type*} (s : Finset τ) (t : τ → Finset κ)
    (order c : τ → κ → ℝ) (coeff : τ → ℝ) {r θ : ℝ} (hθ : 0 ≤ θ) (hθr : θ < r)
    (hc : ∀ j ∈ s, ∀ k ∈ t j, 0 ≤ c j k) (hcoeff : ∀ j ∈ s, 0 ≤ coeff j)
    (htotal : ∀ j ∈ s, ∑ k ∈ t j, order j k ≤ r)
    (hgap : ∀ j ∈ s, (∑ k ∈ t j, order j k) < r ∨ (1 < (t j).card ∧ 0 < θ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : I → I) (u : I → ℝ) (b : I → τ → κ → ℝ),
      (∀ i, 0 ≤ u i) →
      (∀ i, ∀ j ∈ s, ∀ k ∈ t j,
        0 ≤ b i j k ∧ b i j k ≤ c j k * (1 + u i) ^ ((order j k - θ) / (r - θ))) →
      (∀ i, u i ≤ u (g i) / 4 + ∑ j ∈ s, coeff j * ∏ k ∈ t j, b (g i) j k) →
      ∀ i, (SubexponentialChain g u i ∨ ∃ p : ℕ, 0 < p ∧ g^[p] i = i) → u i ≤ B := by
  let e (j : τ) (k : κ) := (order j k - θ) / (r - θ)
  let E (j : τ) := ∑ k ∈ t j, e j k
  let A (j : τ) := coeff j * ∏ k ∈ t j, c j k
  have hE : ∀ j ∈ s, E j < 1 := by
    intro j hj
    rcases (t j).eq_empty_or_nonempty with h | h
    · simp [E, h]
    · exact interpolation_exponents_lt_one h (order j) hθ hθr (htotal j hj) (hgap j hj)
  obtain ⟨α, hα, hmax⟩ : ∃ α : ℝ, α < 1 ∧ ∀ j ∈ s, E j ≤ α := by
    rcases s.eq_empty_or_nonempty with h | h
    · exact ⟨0, zero_lt_one, by simp [h]⟩
    · obtain ⟨j, hj, hmax⟩ := s.exists_max_image E h
      exact ⟨E j, hE j hj, hmax⟩
  have hA : ∀ j ∈ s, 0 ≤ A j :=
    fun j hj => mul_nonneg (hcoeff j hj) (Finset.prod_nonneg (hc j hj))
  have hsum : 0 ≤ ∑ j ∈ s, A j := Finset.sum_nonneg hA
  refine ⟨2 * absorptionOffset (∑ j ∈ s, A j) α,
    mul_nonneg zero_le_two (absorptionOffset_nonneg hsum α), ?_⟩
  intro g u b hu hb hrec
  have hstep : ∀ i, u i ≤ u (g i) / 4 + (∑ j ∈ s, A j) * (1 + u (g i)) ^ α := by
    intro i
    rw [Finset.sum_mul]
    refine (hrec i).trans (add_le_add le_rfl (Finset.sum_le_sum ?_))
    intro j hj
    have hprod := interpolation_product_bound (t j) (b (g i) j) (c j) (e j)
      (hu (g i)) (fun k hk => (hb (g i) j hj k hk).1) (fun k hk => (hb (g i) j hj k hk).2)
    calc
      coeff j * (∏ k ∈ t j, b (g i) j k)
          ≤ coeff j * ((∏ k ∈ t j, c j k) * (1 + u (g i)) ^ E j) :=
        mul_le_mul_of_nonneg_left hprod (hcoeff j hj)
      _ = A j * (1 + u (g i)) ^ E j := (mul_assoc _ _ _).symm
      _ ≤ A j * (1 + u (g i)) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (hu (g i)))
            (hmax j hj)) (hA j hj)
  rintro i (hg | ⟨p, hp, hret⟩)
  · exact subexponential_absorption hsum hα hu hstep hg
  · exact periodic_absorption hsum hα hu hstep hp hret

end SmoothDynamics.RankOne
