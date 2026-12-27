/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Distortion of the stable Jacobian on an intrinsic ball

The logarithms are normalized by the stable dimension. Their sums give
the logarithms of the geometric means of the singular values. The
comparison constant is independent of the length of the orbit segment.
-/

@[expose] public section

open Real Finset

namespace SmoothDynamics

/-- The two orbits have normalized one-step log Jacobians `a` and `b`.
The reference orbit has geometric mean `J`. The two speeds at the
sampled point bound its own geometric mean and have ratio at most `D`. -/
def JacobianSample (k : ℕ) (L q D J lower upper : ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, (∀ i < k, |a i - b i| ≤ L * q ^ i) ∧
    J = exp (∑ i ∈ range k, b i) ∧
    lower ≤ exp (∑ i ∈ range k, a i) ∧
    exp (∑ i ∈ range k, a i) ≤ upper ∧ upper ≤ D * lower

namespace JacobianSample

variable {k : ℕ} {L q D J lower upper : ℝ}

/-- A Hölder one-step log Jacobian and contraction of the intrinsic
distances `r i` give geometric decay with ratio θ raised to the Hölder
exponent. Neither the leaf nor its metric has to be fixed along an orbit. -/
theorem of_holder {C R θ α : ℝ} {a b r : ℕ → ℝ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hα : 0 < α) (hr : ∀ i < k, 0 ≤ r i)
    (h₀ : r 0 ≤ R) (hcon : ∀ i < k, r (i + 1) ≤ θ * r i)
    (hh : ∀ i < k, |a i - b i| ≤ C * (r i) ^ α)
    (hJ : J = exp (∑ i ∈ range k, b i))
    (hl : lower ≤ exp (∑ i ∈ range k, a i))
    (hu : exp (∑ i ∈ range k, a i) ≤ upper) (hD : upper ≤ D * lower) :
    JacobianSample k (C * R ^ α) (θ ^ α) D J lower upper := by
  refine ⟨a,b,?_,hJ,hl,hu,hD⟩
  intro i hi
  have hR : 0 ≤ R := (hr 0 (Nat.zero_lt_of_lt hi)).trans h₀
  have hdist : r i ≤ θ^i * R := by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (hcon i (by omega)).trans (mul_le_mul_of_nonneg_left (ih (by omega)) hθ)
  calc
    _ ≤ C * (r i) ^ α := hh i hi
    _ ≤ C * (θ^i * R) ^ α :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (hr i hi) hdist hα.le) hC
    _ = C * R ^ α * (θ ^ α) ^ i := by
      rw [Real.mul_rpow (pow_nonneg hθ _) hR, ← Real.rpow_natCast_mul hθ,
        mul_comm (i : ℝ) α, Real.rpow_mul_natCast hθ]
      ring

/-- The determinant identity converts a list of singular values to
bounds for the geometric mean. The input on the right is the product
of the one-step absolute Jacobians in dimension `d`. -/
theorem of_singular_values {C R θ α : ℝ} {a b r : ℕ → ℝ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hα : 0 < α) (hr : ∀ i < k, 0 ≤ r i)
    (h₀ : r 0 ≤ R) (hcon : ∀ i < k, r (i + 1) ≤ θ * r i)
    (hh : ∀ i < k, |a i - b i| ≤ C * (r i) ^ α)
    (hJ : J = exp (∑ i ∈ range k, b i))
    {d : ℕ} (hd : d ≠ 0) (σ : Fin d → ℝ)
    (hσ : ∀ i, lower ≤ σ i ∧ σ i ≤ upper) (hl : 0 ≤ lower)
    (hdet : (∏ i, σ i) = ∏ i ∈ range k, (exp (a i)) ^ d)
    (hD : upper ≤ D * lower) :
    JacobianSample k (C * R ^ α) (θ ^ α) D J lower upper := by
  rw [Finset.prod_pow, ← Real.exp_sum] at hdet
  refine of_holder hC hθ hα hr h₀ hcon hh hJ ?_ ?_ hD
  · apply le_of_pow_le_pow_left₀ hd (exp_pos _).le
    rw [← hdet]
    have h : (∏ _ : Fin d, lower) ≤ ∏ i, σ i :=
      prod_le_prod₀ (fun _ _ => hl) (fun i _ => (hσ i).1)
    simpa using h
  · have hu := hl.trans ((hσ ⟨0, Nat.pos_of_ne_zero hd⟩).1.trans
      (hσ ⟨0, Nat.pos_of_ne_zero hd⟩).2)
    apply le_of_pow_le_pow_left₀ hd hu
    rw [← hdet]
    have h : (∏ i, σ i) ≤ ∏ _ : Fin d, upper :=
      prod_le_prod₀ (fun i _ => hl.trans (hσ i).1) (fun i _ => (hσ i).2)
    simpa using h

/-- Sum the logarithmic differences without an orbit-length factor. -/
theorem variation {a b : ℕ → ℝ} (h : ∀ i < k, |a i - b i| ≤ L * q ^ i)
    (hL : 0 ≤ L) (hq : 0 ≤ q) (hq' : q < 1) :
    |(∑ i ∈ range k, a i) - ∑ i ∈ range k, b i| ≤ L / (1 - q) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans ?_
  rw [← Finset.mul_sum, le_div_iff₀ (sub_pos.mpr hq'), mul_assoc]
  have hgeom := geom_sum_mul q k
  apply mul_le_of_le_one_right hL
  linarith only [hgeom, pow_nonneg hq k]

/-- Uniform comparison of the two geometric means. -/
theorem mean_compare {a b : ℕ → ℝ} (h : ∀ i < k, |a i - b i| ≤ L * q ^ i)
    (hL : 0 ≤ L) (hq : 0 ≤ q) (hq' : q < 1) :
    exp (∑ i ∈ range k, b i) / exp (L / (1 - q)) ≤ exp (∑ i ∈ range k, a i) ∧
      exp (∑ i ∈ range k, a i) ≤ exp (L / (1 - q)) * exp (∑ i ∈ range k, b i) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp (variation h hL hq hq')
  rw [← exp_sub, ← exp_add, exp_le_exp, exp_le_exp]
  constructor <;> linarith only [hlo,hhi]

theorem positive (h : JacobianSample k L q D J lower upper) : 0 < J := by
  obtain ⟨_,b,_,rfl,_⟩ := h
  exact exp_pos _

/-- A single distortion factor transports the reference geometric mean
to bounds on every speed at the sampled point. -/
theorem compare (h : JacobianSample k L q D J lower upper) (hL : 0 ≤ L)
    (hq : 0 ≤ q) (hq' : q < 1) (hD : 1 ≤ D) :
    J / (exp (L / (1 - q)) * D) ≤ lower ∧ upper ≤ exp (L / (1 - q)) * D * J := by
  obtain ⟨a,b,hdec,rfl,hl,hu,hspread⟩ := h
  obtain ⟨hlo,hhi⟩ := mean_compare hdec hL hq hq'
  have hp := zero_lt_one.trans_le hD
  constructor
  · rw [div_mul_eq_div_div, div_le_iff₀ hp, mul_comm lower]
    exact hlo.trans (hu.trans hspread)
  · refine hspread.trans ((mul_le_mul_of_nonneg_left (hl.trans hhi) hp.le).trans_eq ?_)
    ring

end JacobianSample

end SmoothDynamics
