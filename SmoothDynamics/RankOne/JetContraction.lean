/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetTaylor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential contraction of the derivatives of the iterates

The term with one block in the higher chain rule gives the first derivative
of the return times the highest derivative of the previous iterate. Every
other term contains at least two derivatives of strictly lower orders.
This proves exponential decay at all orders from a bound on the first
derivative strictly smaller than the requested rate.
-/

@[expose] public section

open Function
open scoped ContDiff

namespace SmoothDynamics.RankOne

/-- Every part of a partition with at least two parts has size below the
total order. -/
theorem partSize_lt_of_two_le {k : ℕ} (p : OrderedFinpartition k)
    (hp : 2 ≤ p.length) (i : Fin p.length) : p.partSize i < k := by
  let : Nontrivial (Fin p.length) := Fin.nontrivial_iff_two_le.mpr hp
  obtain ⟨j, hj⟩ := exists_ne i
  exact (Finset.single_lt_sum (s := Finset.univ) (f := p.partSize) hj (Finset.mem_univ i)
    (Finset.mem_univ j) (p.partSize_pos j) (fun _ _ _ => Nat.zero_le _)).trans_eq
      (sum_of_parts p)

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Isolate the top derivative and bound the remaining terms quadratically
in the scale of the lower derivatives. -/
theorem chain_rule_quadratic_remainder {f : E → F} {g : F → V} {x : E}
    {k : ℕ} (hk : 0 < k) (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {A B : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (houter : ∀ j, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ A j)
    (hinner : ∀ j < k, ‖iteratedFDeriv ℝ j f x‖ ≤ B j * a) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤
      ‖fderiv ℝ g (f x)‖ * ‖iteratedFDeriv ℝ k f x‖ +
      (∑ p : OrderedFinpartition k, A p.length * ∏ i, B (p.partSize i)) * a ^ 2 := by
  refine (chain_rule_norm_sum k hg hf).trans ?_
  rw [Finset.sum_mul]
  refine sum_one_principal (fun p : OrderedFinpartition k => p.length = 1)
    (mul_nonneg (norm_nonneg (fderiv ℝ g (f x))) (norm_nonneg (iteratedFDeriv ℝ k f x)))
    one_part_unique ?_ ?_
  · intro p hp
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (hA _) (Finset.prod_nonneg fun _ _ => hB _)) (sq_nonneg a)))
    have hprod : (∏ i, ‖iteratedFDeriv ℝ (p.partSize i) f x‖) =
        ‖iteratedFDeriv ℝ k f x‖ := by
      calc
        _ = ∏ _ : Fin p.length, ‖iteratedFDeriv ℝ k f x‖ :=
          Finset.prod_congr rfl fun i _ =>
            congrArg (fun j => ‖iteratedFDeriv ℝ j f x‖) (one_part p hp i)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp, pow_one]
    rw [hprod, hp, norm_iteratedFDeriv_one]
  intro p hp
  have hl : 2 ≤ p.length := by
    have := p.length_pos hk
    omega
  have hprod : (∏ i, ‖iteratedFDeriv ℝ (p.partSize i) f x‖) ≤
      ∏ i, B (p.partSize i) * a :=
    Finset.prod_le_prod₀ (fun i _ => norm_nonneg (iteratedFDeriv ℝ (p.partSize i) f x))
      (fun i _ => hinner _ (partSize_lt_of_two_le p hl i))
  refine (mul_le_mul (houter p.length) hprod
    (Finset.prod_nonneg fun i _ => norm_nonneg (iteratedFDeriv ℝ (p.partSize i) f x))
    (hA _)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha' hl)
    (mul_nonneg (hA _) (Finset.prod_nonneg fun _ _ => hB _))

/-- Solve the recurrence with a strict gap between the coefficient of the
top derivative and the target contraction rate. -/
theorem geometric_recurrence_bound {q c C R : ℝ}
    (hq : 0 ≤ q) (hqc : q < c) (hc : c ≤ 1) (hC : 0 ≤ C)
    (u : ℕ → ℝ) (h0 : u 0 ≤ R) (hstep : ∀ n, u (n + 1) ≤ q * u n + C * (c ^ n) ^ 2)
    (n : ℕ) : u n ≤ max R (C / (c - q)) * c ^ n := by
  let M := max R (C / (c - q))
  have hm : C ≤ M * (c - q) :=
    (div_le_iff₀ (sub_pos.mpr hqc)).mp (le_max_right _ _)
  have hbound : q * M + C ≤ M * c := by linarith only [hm]
  have hc0 := hq.trans hqc.le
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact h0.trans (le_max_left _ _)
  | succ n ih =>
    have hn := pow_nonneg hc0 n
    have hs : (c ^ n) ^ 2 ≤ c ^ n := by
      rw [sq]
      exact mul_le_of_le_one_right hn (pow_le_one₀ hc0 hc)
    calc
      u (n + 1) ≤ q * (M * c ^ n) + C * c ^ n :=
        (hstep n).trans (add_le_add (mul_le_mul_of_nonneg_left ih hq)
          (mul_le_mul_of_nonneg_left hs hC))
      _ = (q * M + C) * c ^ n := by ring
      _ ≤ M * c * c ^ n := mul_le_mul_of_nonneg_right hbound hn
      _ = M * c ^ (n + 1) := by rw [pow_succ]; ring

/-- Uniform exponential bounds for the full sequence of derivatives, with a
single contraction rate and constants depending on the order. -/
theorem iterate_derivative_bounds {S : Set E} (hS : IsCompact S) (hs : Convex ℝ S)
    (h0 : (0 : E) ∈ S) {f : E → E} (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (hmap : Set.MapsTo f S S) (hfix : f 0 = 0)
    {q c : ℝ} (hq : 0 ≤ q) (hqc : q < c) (hc : c ≤ 1)
    (hbound : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ q) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧
      ∀ j n x, x ∈ S → ‖iteratedFDeriv ℝ j (f^[n]) x‖ ≤ B j * c ^ n := by
  obtain ⟨A, hA, ha⟩ := compact_derivative_bounds hS hf
  obtain ⟨R, hR, hr⟩ := compact_derivative_bounds hS (g := id) (fun _ _ => contDiffAt_id)
  have horder (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ n x, x ∈ S → ‖iteratedFDeriv ℝ k (f^[n]) x‖ ≤ M * c ^ n := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hlower (j : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ (j < k →
          ∀ n x, x ∈ S → ‖iteratedFDeriv ℝ j (f^[n]) x‖ ≤ b * c ^ n) := by
        by_cases hj : j < k
        · obtain ⟨b, hb, h⟩ := ih j hj
          exact ⟨b, hb, fun _ => h⟩
        · exact ⟨0, le_rfl, fun h => (hj h).elim⟩
      choose B hB hb using hlower
      let C := ∑ p : OrderedFinpartition k, A p.length * ∏ i, B (p.partSize i)
      have hC : 0 ≤ C :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (hA _) (Finset.prod_nonneg fun _ _ => hB _)
      refine ⟨max (R k) (C / (c - q)), (hR k).trans (le_max_left _ _), ?_⟩
      intro n x hx
      refine geometric_recurrence_bound hq hqc hc hC
        (fun m => ‖iteratedFDeriv ℝ k (f^[m]) x‖) (hr k x hx) ?_ n
      intro m
      have hm : f^[m] x ∈ S := hmap.iterate m hx
      by_cases hk : k = 0
      · subst k
        rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, iterate_succ_apply']
        have h := hs.norm_image_sub_le_of_norm_fderiv_le
          (fun y hy => (hf y hy).differentiableAt (by simp)) hbound h0 hm
        rw [hfix, sub_zero, sub_zero] at h
        exact h.trans (le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _)))
      have hc0 := hq.trans hqc.le
      rw [iterate_succ']
      refine (chain_rule_quadratic_remainder (Nat.pos_of_ne_zero hk) (hf _ hm)
        (smooth_iterate_at hf hmap m x hx) (pow_nonneg hc0 m) (pow_le_one₀ hc0 hc)
        hA hB (fun j => ha j _ hm) (fun j hj => hb j hj m x hx)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_right (hbound _ hm)
        (norm_nonneg (iteratedFDeriv ℝ k (f^[m]) x))) le_rfl
  choose B hB hb using horder
  exact ⟨B, hB, hb⟩

end SmoothDynamics.RankOne
