/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Detecting a single rapidly oscillating summand by translations

For a series of sines with pairwise nonproportional real frequencies,
each unwanted summand can be killed by averaging two translates that
leave a chosen summand fixed. This gives the coefficient bound without
constructing a Haar integral. Apply the same test to finite differences
to recover rapid decay for smooth periodic sums.

This is the obstruction in the proof of Theorem B. The argument uses
the series only through uniform convergence. In particular it does not
differentiate the series term by term.
-/

@[expose] public section

open Filter
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]

/-- One translation for each unwanted summand. It is enough to separate
the selected summand from each of the others individually. -/
def SeparatesMode (u : ℕ → E → V) (i : ℕ) : Prop :=
  ∀ j, j ≠ i → ∃ a : E, (∀ x, u i (x + a) = u i x) ∧ (∀ x, u j (x + a) = -u j x)

variable [NormedSpace ℝ V]

private theorem twice_norm (y : V) : ‖y + y‖ = 2 * ‖y‖ := by
  rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]

private theorem finite_mode_bound {u : ℕ → E → V} {i : ℕ} {A : ℝ}
    (hs : SeparatesMode u i) (t : Finset ℕ) (hi : i ∉ t)
    (hb : ∀ x, ‖u i x + ∑ j ∈ t, u j x‖ ≤ A) (x : E) : ‖u i x‖ ≤ A := by
  induction t using Finset.induction_on generalizing u A with
  | empty => simpa using hb x
  | @insert j t hj ih =>
    have hji : j ≠ i := fun h => hi (Finset.mem_insert.mpr (.inl h.symm))
    obtain ⟨a, hfix, hflip⟩ := hs j hji
    let w := fun k y => u k y + u k (y + a)
    have hsep : SeparatesMode w i := by
      intro k hk
      obtain ⟨b, h₁, h₂⟩ := hs k hk
      refine ⟨b, ?_, ?_⟩
      · intro y
        unfold w
        rw [add_right_comm y b a, h₁, h₁]
      · intro y
        unfold w
        rw [add_right_comm y b a, h₂, h₂, neg_add]
    have hbound (y : E) : ‖w i y + ∑ k ∈ t, w k y‖ ≤ A + A := by
      have h := (norm_add_le _ _).trans (add_le_add (hb y) (hb (y + a)))
      rw [Finset.sum_insert hj, Finset.sum_insert hj, hflip, hfix] at h
      unfold w
      rw [Finset.sum_add_distrib, hfix]
      convert h using 2
      abel
    have h := ih hsep (fun h => hi (Finset.mem_insert_of_mem h)) hbound
    unfold w at h
    rw [hfix, twice_norm] at h
    linarith only [h]

/-- A uniform bound for the sum bounds each separated summand. -/
theorem SeparatesMode.norm_le {u : ℕ → E → V} {i : ℕ} {f : E → V} {A : ℝ}
    (hs : SeparatesMode u i)
    (hl : TendstoUniformly (fun t : Finset ℕ => fun x => ∑ j ∈ t, u j x) f atTop)
    (hb : ∀ x, ‖f x‖ ≤ A) (x : E) : ‖u i x‖ ≤ A := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, hti⟩ := ((Metric.tendstoUniformly_iff.mp hl ε hε).and
    (eventually_ge_atTop ({i} : Finset ℕ))).exists
  have hi : i ∈ t := hti (Finset.mem_singleton_self _)
  refine finite_mode_bound hs (t.erase i) (Finset.notMem_erase _ _) ?_ x
  intro y
  rw [Finset.add_sum_erase t (fun j => u j y) hi]
  have h := ht y
  rw [dist_comm, dist_eq_norm] at h
  exact (norm_le_norm_add_norm_sub' _ (f y)).trans (add_le_add (hb y) h.le)

variable [NormedSpace ℝ E]

/-- The finite difference in a half-period doubles the selected mode.
Iterating this observation yields a bound at any order. -/
theorem SeparatesMode.derivative_bound {u : ℕ → E → V} {i : ℕ} {f : E → V} {A : ℝ}
    (hs : SeparatesMode u i)
    (hl : TendstoUniformly (fun t : Finset ℕ => fun x => ∑ j ∈ t, u j x) f atTop)
    {a : E} (ha : ∀ x, u i (x + a) = -u i x)
    (hf : ContDiff ℝ ∞ f) (r : ℕ) (hb : ∀ x, ‖iteratedFDeriv ℝ r f x‖ ≤ A)
    (x : E) : 2 ^ r * ‖u i x‖ ≤ A * ‖a‖ ^ r := by
  induction r generalizing u f A with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    exact hs.norm_le hl (fun y => by simpa using hb y) x
  | succ r ih =>
    let w := fun k y => u k (y + a) - u k y
    let g := (fun y => f (y + a)) - f
    have hsep : SeparatesMode w i := by
      intro j hj
      obtain ⟨b, h₁, h₂⟩ := hs j hj
      refine ⟨b, ?_, ?_⟩
      · intro y
        unfold w
        rw [add_right_comm y b a, h₁, h₁]
      · intro y
        unfold w
        rw [add_right_comm y b a, h₂, h₂, neg_sub_neg, neg_sub]
    have hflip (y : E) : w i (y + a) = -w i y := by
      unfold w
      rw [ha (y + a), neg_sub, ha y]
      abel
    have hlim : TendstoUniformly (fun t : Finset ℕ => fun y => ∑ j ∈ t, w j y) g atTop := by
      simp only [w, Finset.sum_sub_distrib]
      exact (hl.comp (fun y => y + a)).sub hl
    have ht : ContDiff ℝ ∞ (fun y => f (y + a)) :=
      hf.comp (contDiff_id.add contDiff_const)
    have hg : ContDiff ℝ ∞ g := ht.sub hf
    have hk (y : E) : ‖iteratedFDeriv ℝ r g y‖ ≤ A * ‖a‖ := by
      unfold g
      rw [iteratedFDeriv_sub_apply (i := r) (ht.contDiffAt.of_le (by simp))
        (hf.contDiffAt.of_le (by simp)), iteratedFDeriv_comp_add_right]
      have hder (z : E) : DifferentiableAt ℝ (iteratedFDeriv ℝ r f) z :=
        hf.contDiffAt.differentiableAt_iteratedFDeriv
          (ENat.natCast_lt_of_coe_top_le_withTop le_rfl r)
      have htop (z : E) : ‖fderiv ℝ (iteratedFDeriv ℝ r f) z‖ ≤ A := by
        rw [norm_fderiv_iteratedFDeriv]
        exact hb z
      have h := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hder z) (fun z _ => htop z) (Set.mem_univ y) (Set.mem_univ (y + a))
      rwa [add_sub_cancel_left] at h
    have h := ih hsep hlim hflip hg hk
    have heq : ‖w i x‖ = 2 * ‖u i x‖ := by
      unfold w
      rw [ha, sub_eq_add_neg, twice_norm, norm_neg]
    rw [heq] at h
    rw [pow_succ, pow_succ, mul_assoc, ← mul_assoc A, mul_right_comm A]
    exact h

/-- Smooth functions invariant under a cocompact group of translations
have bounded derivatives of every order. It suffices to move every point
into one compact set by some period. -/
theorem bounded_derivatives_of_periods {f : E → V} (hf : ContDiff ℝ ∞ f)
    {s : Set E} (hs : IsCompact s)
    (hp : ∀ x, ∃ a : E, x + a ∈ s ∧ ∀ y, f (y + a) = f y) (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖iteratedFDeriv ℝ r f x‖ ≤ K := by
  have hc : Continuous fun x => iteratedFDeriv ℝ r f x :=
    hf.continuous_iteratedFDeriv (by simp)
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|K|, abs_nonneg _, fun x => ?_⟩
  obtain ⟨a, ha, h⟩ := hp x
  have e := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) r a x
  rw [show (fun y => f (y + a)) = f from funext h] at e
  rw [e]
  exact (hK _ ha).trans (le_abs_self _)

/-- An exponentially shrinking half-period cannot coexist with an
exponential lower bound on the amplitudes of a smooth periodic sum.
The number `M` can be arbitrarily large. -/
theorem not_contDiff_of_small_flips {u : ℕ → E → V} {f : E → V}
    (hsep : ∀ i, SeparatesMode u i)
    (hl : TendstoUniformly (fun t : Finset ℕ => fun x => ∑ j ∈ t, u j x) f atTop)
    {s : Set E} (hs : IsCompact s)
    (hp : ∀ x, ∃ a : E, x + a ∈ s ∧ ∀ y, f (y + a) = f y)
    {C δ c M : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hc : 0 < c) (hM : 0 ≤ M)
    (hflip : ∀ i : ℕ, ∃ a : E, ‖a‖ ≤ C * δ ^ i ∧ ∀ x, u i (x + a) = -u i x)
    (hamp : ∀ i : ℕ, ∃ x, c ≤ M ^ i * ‖u i x‖) :
    ¬ContDiff ℝ ∞ f := by
  intro hf
  have hm : Tendsto (fun r : ℕ => M * δ ^ r) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hδ₁).const_mul M
  obtain ⟨r, hr⟩ := (hm.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨K, hK, hb⟩ := bounded_derivatives_of_periods hf hs hp r
  have ht : Tendsto (fun i : ℕ => K * C ^ r * (M * δ ^ r) ^ i) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hM (pow_nonneg hδ r)) hr).const_mul
        (K * C ^ r)
  obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds hc)).exists
  obtain ⟨a, ha, hneg⟩ := hflip i
  obtain ⟨x, hx⟩ := hamp i
  apply hi.not_ge
  calc
    c ≤ M ^ i * ‖u i x‖ := hx
    _ ≤ M ^ i * (2 ^ r * ‖u i x‖) :=
      mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)) (pow_nonneg hM i)
    _ ≤ M ^ i * (K * ‖a‖ ^ r) :=
      mul_le_mul_of_nonneg_left ((hsep i).derivative_bound hl hneg hf r hb x) (pow_nonneg hM i)
    _ ≤ M ^ i * (K * (C * δ ^ i) ^ r) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha r) hK) (pow_nonneg hM i)
    _ = K * C ^ r * (M * δ ^ r) ^ i := by
      rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm i r, pow_mul]
      ring

end SmoothDynamics.RankOne
