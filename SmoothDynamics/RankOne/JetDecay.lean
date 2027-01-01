/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetSpace
public import SmoothDynamics.RankOne.JetContraction
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Contraction of scalar jets

At a fixed point the outer derivatives in the chain rule are coefficients
of the original jet. The norm of the jet bounds all of them at once.
Each positive-order term contains at least one derivative of the inner
iterate and therefore decays at the prescribed rate. The constant term
vanishes by the definition of the scalar jet space.
-/

@[expose] public section

open Function
open scoped ContDiff

universe u

namespace SmoothDynamics.RankOne.ScalarJet

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each coefficient of a power of the pullback is obtained by composing
with the corresponding iterate of the map. -/
theorem action_pow_coefficient (d : ℕ) {f : E → E} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (n : ℕ) (g : germs E) (i : Fin d) :
    ((action d hf h0 ^ n) (jet E d g)).val i =
      iteratedFDeriv ℝ i (g.val ∘ f^[n]) 0 := by
  induction n generalizing g with
  | zero =>
    change ((action d hf h0 ^ 0) (jet E d g)).val i = (jet E d g).val i
    rw [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, action_jet, iterate_succ']
    exact ih (pull hf h0 g)

private theorem coefficient_bound {d k : ℕ} (g : germs E) (hk : k < d)
    {u : E → E} (hu : ContDiffAt ℝ ∞ u 0) (hu0 : u 0 = 0)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j)
    (hb : ∀ j, ‖iteratedFDeriv ℝ j u 0‖ ≤ B j * a) :
    ‖iteratedFDeriv ℝ k (g.val ∘ u) 0‖ ≤
      (∑ p : OrderedFinpartition k, ∏ i, B (p.partSize i)) * a * ‖jet E d g‖ := by
  by_cases hk₀ : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero, comp_apply, hu0, g.property.2, norm_zero]
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ hB _) ha) (norm_nonneg (jet E d g))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (chain_rule_norm_sum k g.property.1.contDiffAt hu).trans (Finset.sum_le_sum ?_)
  intro p _
  have ho : ‖iteratedFDeriv ℝ p.length g.val (u 0)‖ ≤ ‖jet E d g‖ := by
    rw [hu0]
    exact norm_le_pi_norm (coefficients E d g) ⟨p.length, lt_of_le_of_lt p.length_le hk⟩
  have hp : (∏ i, ‖iteratedFDeriv ℝ (p.partSize i) u 0‖) ≤
      ∏ i, B (p.partSize i) * a :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hb (p.partSize i))
  have hl : 1 ≤ p.length := p.length_pos (Nat.pos_of_ne_zero hk₀)
  have hpow : a ^ p.length ≤ a := by
    simpa only [pow_one] using pow_le_pow_of_le_one ha ha' hl
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  rw [mul_comm _ ‖jet E d g‖]
  exact mul_le_mul ho (hp.trans (mul_le_mul_of_nonneg_left hpow
    (Finset.prod_nonneg fun _ _ ↦ hB _))) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (norm_nonneg (jet E d g))

/-- A single constant works for every jet. Only the first derivative at
the fixed point needs to satisfy the strict contraction bound. -/
theorem action_pow_bound (d : ℕ) {f : E → E} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    {c : ℝ} (hfc : ‖fderiv ℝ f 0‖ < c) (hc : c < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (q : Space E d), ‖(action d hf h0 ^ n) q‖ ≤ C * c ^ n * ‖q‖ := by
  have hm : Set.MapsTo f ({0} : Set E) {0} := by
    intro x hx
    exact Set.mem_singleton_iff.mpr ((congrArg f (Set.mem_singleton_iff.mp hx)).trans h0)
  have hs : ∀ x ∈ ({0} : Set E), ContDiffAt ℝ ∞ f x := fun _ _ ↦ hf.contDiffAt
  have hz : (0 : E) ∈ ({0} : Set E) := by simp
  have hc₀ := (norm_nonneg _).trans hfc.le
  obtain ⟨B, hB, hb⟩ := iterate_derivative_bounds isCompact_singleton
    (convex_singleton (0 : E)) hz hs hm h0 (norm_nonneg _) hfc hc.le
    (fun _ hx ↦ le_of_eq (congrArg (fun z ↦ ‖fderiv ℝ f z‖) (Set.mem_singleton_iff.mp hx)))
  let K (i : Fin d) := ∑ p : OrderedFinpartition i, ∏ j, B (p.partSize j)
  have hK (i : Fin d) : 0 ≤ K i :=
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hB _
  have hsum : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ ↦ hK i
  refine ⟨∑ i, K i, hsum, ?_⟩
  intro n q
  obtain ⟨g, rfl⟩ := jet_surjective E d q
  have hn := pow_nonneg hc₀ n
  change ‖((action d hf h0 ^ n) (jet E d g)).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hsum hn)
    (norm_nonneg (jet E d g)))).mpr
  intro i
  rw [action_pow_coefficient]
  refine (coefficient_bound g i.isLt (smooth_iterate_at hs hm n 0 hz)
    (iterate_fixed h0 n) hn (pow_le_one₀ hc₀ hc.le) hB (fun j ↦ hb j n 0 hz)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := K) (fun j _ ↦ hK j) (Finset.mem_univ i)) hn)
      (norm_nonneg (jet E d g))

/-- Pointwise exponential decay for the orbit of a given jet. -/
theorem action_pow_bound_at (d : ℕ) {f : E → E} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    {c : ℝ} (hfc : ‖fderiv ℝ f 0‖ < c) (hc : c < 1) (q : Space E d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(action d hf h0 ^ n) q‖ ≤ C * c ^ n := by
  obtain ⟨C, hC, h⟩ := action_pow_bound d hf h0 hfc hc
  exact ⟨C * ‖q‖, mul_nonneg hC (norm_nonneg q), fun n ↦
    (h n q).trans_eq (mul_right_comm C (c ^ n) ‖q‖)⟩

end SmoothDynamics.RankOne.ScalarJet
