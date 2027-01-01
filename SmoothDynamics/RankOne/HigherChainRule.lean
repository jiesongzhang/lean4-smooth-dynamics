/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Order.Fin.Tuple
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Partition sums for the higher chain rule

The terms with a single block and the terms with the maximal number
of blocks have no multiplicity. These facts let us preserve sharp
leading coefficients in the estimates for compositions and iterates.
-/

@[expose] public section

open scoped ContDiff

namespace SmoothDynamics.RankOne

/-- The orders of the derivatives of the inner map add up to the total order. -/
theorem sum_of_parts {n : ℕ} (p : OrderedFinpartition n) :
    ∑ i, p.partSize i = n := by
  simpa using p.sum_sigma_eq_sum (fun _ => (1 : ℕ))

private theorem increasing_fin_id {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) : g = id := by
  funext i
  refine le_antisymm ?_ (hg.id_le i)
  simpa using ((Fin.rev_strictAnti.comp_strictMono hg).comp Fin.rev_strictAnti).id_le (Fin.rev i)

/-- If a partition has as many blocks as elements, all blocks are singletons. -/
theorem full_partition {n : ℕ} (p : OrderedFinpartition n) (hp : p.length = n) :
    p = OrderedFinpartition.atomic n := by
  have hs : ∀ i, p.partSize i = 1 := by
    intro i
    by_contra h
    have hle (j : Fin p.length) : 1 ≤ p.partSize j := p.partSize_pos j
    have hlt : (∑ _ : Fin p.length, (1 : ℕ)) < ∑ j, p.partSize j :=
      Finset.sum_lt_sum (fun j _ => hle j)
        ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) (Ne.symm h)⟩
    rw [sum_of_parts p] at hlt
    simp [hp] at hlt
  rcases p with ⟨l, s, hs₀, e, he, hm, hd, hc⟩
  change l = n at hp
  subst l
  obtain rfl : s = fun _ => 1 := funext hs
  have heq : e = fun i _ => i := by
    funext i j
    have hz : j = ⟨1 - 1, Nat.sub_one_lt_of_lt (hs₀ i)⟩ := Subsingleton.elim _ _
    rw [hz]
    exact congrFun (increasing_fin_id hm) i
  subst e
  rfl

/-- A partition with one block places every point in that block. -/
theorem one_part {n : ℕ} (p : OrderedFinpartition n) (hp : p.length = 1) :
    ∀ i, p.partSize i = n := by
  have hs := sum_of_parts p
  rcases p with ⟨l, s, _, e, _, _, _, _⟩
  change l = 1 at hp
  subst l
  change ∀ i : Fin 1, s i = n
  intro i
  change ∑ i, s i = n at hs
  rw [show i = 0 from Subsingleton.elim _ _]
  simpa using hs

/-- Two ordered partitions with a single block coincide. -/
theorem one_part_unique {n : ℕ} (p q : OrderedFinpartition n)
    (hp : p.length = 1) (hq : q.length = 1) : p = q := by
  have hs := one_part p hp
  have ht := one_part q hq
  rcases p with ⟨l, s, _, e, he, _, _, _⟩
  rcases q with ⟨m, t, _, d, hd, _, _, _⟩
  change l = 1 at hp
  change m = 1 at hq
  subst l m
  obtain rfl : s = fun _ => n := funext hs
  obtain rfl : t = fun _ => n := funext ht
  have heq : e = d := funext fun i => (increasing_fin_id (he i)).trans
    (increasing_fin_id (hd i)).symm
  subst e
  rfl

/-- Separate a possible principal term from a sum, paying its cost at most once. -/
theorem sum_one_principal {α : Type*} [Fintype α] (P : α → Prop) {u c : α → ℝ}
    {A : ℝ} (hA : 0 ≤ A) (huniq : ∀ i j, P i → P j → i = j)
    (hmain : ∀ i, P i → u i ≤ A + c i) (hrest : ∀ i, ¬P i → u i ≤ c i) :
    ∑ i, u i ≤ A + ∑ i, c i := by
  classical
  by_cases h : ∃ i, P i
  · obtain ⟨i, hi⟩ := h
    calc
      _ ≤ ∑ j, ((if j = i then A else 0) + c j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = i
        · subst j
          simpa using hmain i hi
        · simpa [hj] using hrest j (fun hj' => hj (huniq j i hj' hi))
      _ = _ := by simp [Finset.sum_add_distrib]
  · exact (Finset.sum_le_sum (fun i _ => hrest i fun hi => h ⟨i, hi⟩)).trans
      (le_add_of_nonneg_left hA)

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The norm form of the higher chain rule, retaining the order of every
derivative in each summand. -/
theorem chain_rule_norm_sum {f : E → F} {g : F → V} {x : E} (k : ℕ)
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ ∑ c : OrderedFinpartition k,
      ‖iteratedFDeriv ℝ c.length g (f x)‖ *
        ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ := by
  rw [iteratedFDeriv_comp hg hf (i := k) (by simp)]
  unfold FormalMultilinearSeries.taylorComp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro c _
  exact c.norm_compAlongOrderedFinpartition_le (iteratedFDeriv ℝ c.length g (f x))
    (fun i => iteratedFDeriv ℝ (c.partSize i) f x)

end SmoothDynamics.RankOne
