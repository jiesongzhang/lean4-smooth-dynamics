/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetContraction
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Choose

/-!
# Derivative bounds for a family of inverse branches

Freeze the differential of the forward map at the image of a point
and subtract that linear map. The one-block term in the higher chain
rule then vanishes. All remaining factors involve derivatives of the
inverse branch of strictly lower order. A lower bound for the frozen
differential recovers the top derivative of the inverse branch.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Pointwise

variable {k : ℕ} {x : E} {e : E → F} {f g : F → E} {A B : ℕ → ℝ}

private theorem linear_higher_derivative_zero (L : F →L[ℝ] E) (y : F) (hk : 2 ≤ k) :
    iteratedFDeriv ℝ k L y = 0 := by
  cases k with
  | zero => omega
  | succ j =>
    have hj : j ≠ 0 := by omega
    have hL : fderiv ℝ L = fun _ : F => L := funext fun _ => L.fderiv
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_fderiv, hL, iteratedFDeriv_const_of_ne hj, Pi.zero_apply,
      norm_zero]

/-- All positive-order derivatives of the identity have norm at most one,
including in the zero-dimensional case. -/
theorem identity_derivative_bound (x : E) (hk : 0 < k) :
    ‖iteratedFDeriv ℝ k (id : E → E) x‖ ≤ 1 := by
  by_cases h : k = 1
  · rw [h, norm_iteratedFDeriv_one, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  have hz := linear_higher_derivative_zero (ContinuousLinearMap.id ℝ E) x
    (show 2 ≤ k by omega)
  change ‖iteratedFDeriv ℝ k (ContinuousLinearMap.id ℝ E) x‖ ≤ 1
  rw [hz, norm_zero]
  exact zero_le_one

private theorem norm_le_of_postcomp (L : F →L[ℝ] E) (T : E [×k]→L[ℝ] F)
    {K : ℝ} (hK : 0 ≤ K) (hl : ∀ z, ‖z‖ ≤ K * ‖L z‖) :
    ‖T‖ ≤ K * ‖L.compContinuousMultilinearMap T‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg hK (norm_nonneg (L.compContinuousMultilinearMap T))) ?_
  intro m
  rw [mul_assoc]
  exact (hl (T m)).trans
    (mul_le_mul_of_nonneg_left ((L.compContinuousMultilinearMap T).le_opNorm m) hK)

/-- If the outer derivative vanishes, the chain rule at order `k` only
needs bounds on derivatives of the inner map through order `k - 1`. -/
theorem composition_bound_of_zero_derivative (hk : 0 < k)
    (he : ContDiffAt ℝ ∞ e x) (hg : ContDiffAt ℝ ∞ g (e x))
    (hz : fderiv ℝ g (e x) = 0)
    (ha : ∀ j, 2 ≤ j → ‖iteratedFDeriv ℝ j g (e x)‖ ≤ A j)
    (hb : ∀ j, 0 < j → j < k → ‖iteratedFDeriv ℝ j e x‖ ≤ B j) :
    ‖iteratedFDeriv ℝ k (g ∘ e) x‖ ≤
      ∑ p : OrderedFinpartition k, |A p.length| * ∏ i, |B (p.partSize i)| := by
  refine (chain_rule_norm_sum k hg he).trans (Finset.sum_le_sum ?_)
  intro p _
  by_cases hp : p.length = 1
  · have hzero : ‖iteratedFDeriv ℝ p.length g (e x)‖ = 0 := by
      rw [hp, norm_iteratedFDeriv_one, hz, norm_zero]
    rw [hzero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hl : 2 ≤ p.length := by
    have := p.length_pos hk
    omega
  refine mul_le_mul ((ha _ hl).trans (le_abs_self _)) ?_
    (Finset.prod_nonneg fun i _ => norm_nonneg (iteratedFDeriv ℝ (p.partSize i) e x))
    (abs_nonneg (A p.length))
  refine Finset.prod_le_prod₀
    (fun i _ => norm_nonneg (iteratedFDeriv ℝ (p.partSize i) e x)) ?_
  intro i _
  exact (hb _ (p.partSize_pos i) (partSize_lt_of_two_le p hl i)).trans (le_abs_self _)

/-- A pointwise estimate for the `k`-th derivative of an inverse branch.
Only the derivatives of the forward map of order at least two need
upper bounds. -/
theorem inverse_derivative_bound (hk : 0 < k)
    (he : ContDiffAt ℝ ∞ e x) (hf : ContDiffAt ℝ ∞ f (e x))
    (hinv : f ∘ e =ᶠ[𝓝 x] id) {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ z, ‖z‖ ≤ K * ‖fderiv ℝ f (e x) z‖)
    (ha : ∀ j, 2 ≤ j → ‖iteratedFDeriv ℝ j f (e x)‖ ≤ A j)
    (hb : ∀ j, 0 < j → j < k → ‖iteratedFDeriv ℝ j e x‖ ≤ B j) :
    ‖iteratedFDeriv ℝ k e x‖ ≤ K *
      (1 + ∑ p : OrderedFinpartition k, |A p.length| * ∏ i, |B (p.partSize i)|) := by
  let L := fderiv ℝ f (e x)
  let g := f - (L : F → E)
  have hL : ContDiffAt ℝ ∞ L (e x) := L.contDiff.contDiffAt
  have hg : ContDiffAt ℝ ∞ g (e x) := hf.sub hL
  have hz : fderiv ℝ g (e x) = 0 := by
    dsimp only [g]
    rw [fderiv_sub (hf.differentiableAt (by simp)) L.differentiableAt, L.fderiv]
    exact sub_self L
  have hupper (j : ℕ) (hj : 2 ≤ j) : ‖iteratedFDeriv ℝ j g (e x)‖ ≤ A j := by
    dsimp only [g]
    rw [iteratedFDeriv_sub_apply (i := j) (contDiffAt_infty.mp hf j) (contDiffAt_infty.mp hL j),
      linear_higher_derivative_zero L _ hj, sub_zero]
    exact ha j hj
  have hrest := composition_bound_of_zero_derivative (A := A) (B := B) hk he hg hz hupper hb
  have heq : (L : F → E) ∘ e =ᶠ[𝓝 x] (id : E → E) - (g ∘ e) := by
    filter_upwards [hinv] with y hy
    change f (e y) = y at hy
    change L (e y) = y - (f (e y) - L (e y))
    rw [hy, sub_sub_cancel]
  have hD := (heq.iteratedFDeriv ℝ k).eq_of_nhds
  rw [L.iteratedFDeriv_comp_left (i := k) he (by simp),
    iteratedFDeriv_sub_apply (i := k) contDiffAt_id (contDiffAt_infty.mp (hg.comp x he) k)] at hD
  refine (norm_le_of_postcomp L (iteratedFDeriv ℝ k e x) hK hl).trans ?_
  rw [hD]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (identity_derivative_bound x hk) hrest)) hK

end Pointwise

/-- Uniform derivative bounds for the inverse branches on a common open
set. The bound is independent of the branch and of the base point. -/
theorem uniform_inverse_derivative_bounds {I : Type*} {s : Set E} {e : I → E → F}
    {f : I → F → E} (hs : IsOpen s)
    (he : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (e i) x)
    (hf : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (f i) (e i x))
    (hinv : ∀ i, EqOn (f i ∘ e i) id s)
    (hl : ∀ i, ∀ x ∈ s, ∀ z, ‖z‖ ≤ 2 * ‖fderiv ℝ (f i) (e i x) z‖)
    (ha : ∀ j : ℕ, 0 < j → ∃ C : ℝ, ∀ i, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ j (f i) (e i x)‖ ≤ C) :
    ∀ k : ℕ, 0 < k → ∃ C : ℝ, ∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (e i) x‖ ≤ C := by
  have houter (j : ℕ) : ∃ C : ℝ, 2 ≤ j → ∀ i, ∀ x ∈ s,
      ‖iteratedFDeriv ℝ j (f i) (e i x)‖ ≤ C := by
    by_cases hj : 2 ≤ j
    · obtain ⟨C, hC⟩ := ha j (by omega)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose A hA using houter
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hlower (j : ℕ) : ∃ C : ℝ, 0 < j → j < k → ∀ i, ∀ x ∈ s,
        ‖iteratedFDeriv ℝ j (e i) x‖ ≤ C := by
      by_cases hj : 0 < j ∧ j < k
      · obtain ⟨C, hC⟩ := ih j hj.2 hj.1
        exact ⟨C, fun _ _ => hC⟩
      · exact ⟨0, fun h h' => (hj ⟨h, h'⟩).elim⟩
    choose B hB using hlower
    refine ⟨2 * (1 + ∑ p : OrderedFinpartition k, |A p.length| * ∏ i, |B (p.partSize i)|), ?_⟩
    intro i x hx
    have hlocal : f i ∘ e i =ᶠ[𝓝 x] id := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact hinv i hy
    exact inverse_derivative_bound (A := A) (B := B) hk (he i x hx) (hf i x hx)
      hlocal zero_le_two (hl i x hx) (fun j hj => hA j hj i x hx)
      (fun j hj hjk => hB j hj hjk i x hx)

end SmoothDynamics.RankOne
