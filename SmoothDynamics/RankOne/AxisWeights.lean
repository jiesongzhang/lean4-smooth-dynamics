/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stable one-dimensional interpolation

Choose one Lagrange rule on the unit interval for every prescribed degree.
Its norm is finite by compactness. We record a perturbation estimate in
which the target function itself only needs to be close to a polynomial.
-/

@[expose] public section

open Finset Polynomial

namespace SmoothDynamics.RankOne.AxisInterpolation

/-- A fixed interpolation rule with a uniform bound on its weights. -/
structure Rule (m : ℕ) where
  node : Fin (m + 1) → ℝ
  weight : Fin (m + 1) → ℝ[X]
  bound : ℝ
  pos : 0 < bound
  inside : ∀ i, |node i| ≤ 1
  degree : ∀ i, (weight i).natDegree ≤ m
  stable : ∀ t : ℝ, |t| ≤ 1 → ∑ i, |(weight i).eval t| ≤ bound
  reproduce : ∀ p : ℝ[X], p.natDegree ≤ m → ∀ t : ℝ,
    p.eval t = ∑ i, p.eval (node i) * (weight i).eval t

/-- The scaled integer nodes and their Lagrange basis give such a rule,
including for degree zero. -/
theorem exists_rule (m : ℕ) : Nonempty (Rule m) := by
  let a := fun i : Fin (m + 1) ↦ (i.val : ℝ) / (m + 1)
  have hd : 0 < (m : ℝ) + 1 := by positivity
  have hi : Set.InjOn a (univ : Finset (Fin (m + 1))) := by
    intro i _ j _ hij
    apply Fin.ext
    exact Nat.cast_injective (R := ℝ) ((div_left_inj₀ hd.ne').mp hij)
  let b := Lagrange.basis univ a
  let l := fun t : ℝ ↦ ∑ i, |(b i).eval t|
  have hl : Continuous l := continuous_finsetSum _ fun i _ ↦ (b i).continuous.abs
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image
    (f := l) hl.continuousOn
  refine ⟨a, b, max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_, ?_, ?_⟩
  · intro i
    have hn : 0 ≤ a i := by unfold a; positivity
    rw [abs_of_nonneg hn]
    exact (div_le_one hd).mpr (by exact_mod_cast i.isLt.le)
  · intro i
    simp only [b, Lagrange.natDegree_basis hi (mem_univ i), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, le_refl]
  · intro t ht
    exact le_trans (hB (Set.mem_image_of_mem l (abs_le.mp ht))) (le_max_right _ _)
  · intro p hp t
    have hdeg : p.degree < ↑(univ : Finset (Fin (m + 1))).card := by
      apply degree_le_natDegree.trans_lt
      rw [card_univ, Fintype.card_fin, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
      exact Nat.lt_succ_of_le hp
    have he := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate hi hdeg)
    simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, b] using he

variable {m : ℕ}

/-- With an error of at most `ε` on the segment and an additional error
of at most `δ` on the samples, the reconstructed value differs by at
most `ε + (ε + δ) * R.bound`. -/
theorem Rule.estimate (R : Rule m) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {f : ℝ → ℝ} {p : ℝ[X]} (hp : p.natDegree ≤ m)
    (he : ∀ t : ℝ, |t| ≤ 1 → |f t - p.eval t| ≤ ε) (w : Fin (m + 1) → ℝ)
    (hw : ∀ i, |f (R.node i) - w i| ≤ δ) {t : ℝ} (ht : |t| ≤ 1) :
    |f t - ∑ i, w i * (R.weight i).eval t| ≤ ε + (ε + δ) * R.bound := by
  refine (abs_sub_le _ (p.eval t) _).trans (add_le_add (he t ht) ?_)
  rw [R.reproduce p hp, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin (m + 1)) : |p.eval (R.node i) - w i| ≤ ε + δ := by
    refine (abs_sub_le _ (f (R.node i)) _).trans (add_le_add ?_ (hw i))
    rw [abs_sub_comm]
    exact he _ (R.inside i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (R.stable t ht) (add_nonneg hε hδ))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

end SmoothDynamics.RankOne.AxisInterpolation
