/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring

/-!
# Exponential estimates on nested sets with holes

A score can grow by at most one per step. On each step, a fixed proportion
of the current weighted mass of the active region must be removed. The sets
and times where the score increases can depend on the point. Summation over
several schedules gives an exponential tail estimate without requiring a
single schedule to work for every point.

The measure may be arclength on one immersed plaque. No measurable choice
of the auxiliary sets or scores across plaques is required.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SmoothDynamics.WeightedPlaque

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Compare a cover of the active region with disjoint holes.
The ambient measure can already include a density. -/
theorem compare_cover {ι : Type*} (I : Finset ι) {U H : ι → Set X} {A D : Set X}
    {κ : ℝ≥0∞} (hcover : A ⊆ ⋃ i ∈ I, U i) (hsub : ∀ i ∈ I, H i ⊆ D)
    (hdis : (I : Set ι).PairwiseDisjoint H) (hm : ∀ i ∈ I, MeasurableSet (H i))
    (hlocal : ∀ i ∈ I, κ * μ (U i) ≤ μ (H i)) :
    κ * μ A ≤ μ D := by
  calc
    _ ≤ κ * ∑ i ∈ I, μ (U i) :=
      mul_le_mul_right ((measure_mono hcover).trans (measure_biUnion_finset_le I U)) _
    _ = ∑ i ∈ I, κ * μ (U i) := Finset.mul_sum ..
    _ ≤ ∑ i ∈ I, μ (H i) := Finset.sum_le_sum hlocal
    _ = μ (⋃ i ∈ I, H i) := (measure_biUnion_finset hdis hm).symm
    _ ≤ μ D := measure_mono (iUnion₂_subset hsub)

/-- Exponential weight associated to the score accumulated so far. -/
noncomputable def weight (t : ℝ) (p : X → ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t * p x))

variable {t : ℝ} {p q : X → ℝ}

theorem measurable_weight (hp : Measurable p) : Measurable (weight t p) :=
  (Real.continuous_exp.measurable.comp (measurable_const.mul hp)).ennreal_ofReal

/-- A single step of the weighted estimate. Only the points whose scores
increase and survive this step require a corresponding loss of mass. -/
theorem step {A B : Set X} (ht : 0 ≤ t) (hp : Measurable p) (hq : Measurable q)
    (hb : MeasurableSet B) (hsub : B ⊆ A) (hinc : ∀ x ∈ B, q x ≤ p x + 1)
    (hloss : ENNReal.ofReal (Real.exp t - 1) *
      (∫⁻ x in {x | p x < q x} ∩ B, weight t p x ∂μ) ≤
        ∫⁻ x in A \ B, weight t p x ∂μ) :
    (∫⁻ x in B, weight t q x ∂μ) ≤ ∫⁻ x in A, weight t p x ∂μ := by
  let κ := ENNReal.ofReal (Real.exp t - 1)
  let V := {x | p x < q x}
  have hV : MeasurableSet V := measurableSet_lt hp hq
  have hκ : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  calc
    _ ≤ ∫⁻ x in B, weight t p x + κ * V.indicator (weight t p) x ∂μ := by
      apply setLIntegral_mono' hb
      intro x hx
      by_cases hv : x ∈ V
      · rw [indicator_of_mem hv, ← one_add_mul]
        have he : 1 + κ = ENNReal.ofReal (Real.exp t) := by
          unfold κ
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hκ, add_sub_cancel]
        rw [he, weight, weight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        simpa only [mul_add, mul_one, add_comm] using
          mul_le_mul_of_nonneg_left (hinc x hx) ht
      · refine le_add_right ?_
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (le_of_not_gt hv) ht))
    _ = (∫⁻ x in B, weight t p x ∂μ) + κ * ∫⁻ x in V ∩ B, weight t p x ∂μ := by
      rw [lintegral_add_left (measurable_weight hp),
        lintegral_const_mul κ ((measurable_weight hp).indicator hV), setLIntegral_indicator hV]
    _ ≤ (∫⁻ x in B, weight t p x ∂μ) + ∫⁻ x in A \ B, weight t p x ∂μ :=
      add_le_add_right hloss _
    _ = _ := by
      rw [add_comm, ← lintegral_union hb disjoint_sdiff_left, sdiff_union_of_subset hsub]

/-- Data of a finite sequence of weighted removals. The last index is
`length`. Scores and domains beyond that index are unused. -/
structure Schedule (μ : Measure X) (t : ℝ) where
  length : ℕ
  domain : ℕ → Set X
  score : ℕ → X → ℝ
  start : ∀ x, score 0 x = 0
  measurable : ∀ j, Measurable (score j)
  measurableSet : ∀ j, MeasurableSet (domain j)
  nested : ∀ j < length, domain (j + 1) ⊆ domain j
  increment : ∀ j < length, ∀ x ∈ domain (j + 1), score (j + 1) x ≤ score j x + 1
  loss : ∀ j < length, ENNReal.ofReal (Real.exp t - 1) *
    (∫⁻ x in {x | score j x < score (j + 1) x} ∩ domain (j + 1),
      weight t (score j) x ∂μ) ≤
        ∫⁻ x in domain j \ domain (j + 1), weight t (score j) x ∂μ

/-- Iteration gives a bound by the initial *unweighted* measure. -/
theorem Schedule.bound (D : Schedule μ t) (ht : 0 ≤ t) {n : ℕ} (hn : n ≤ D.length) :
    (∫⁻ x in D.domain n, weight t (D.score n) x ∂μ) ≤ μ (D.domain 0) := by
  induction n with
  | zero => simp [weight, D.start]
  | succ n ih =>
    exact (step ht (D.measurable n) (D.measurable (n + 1)) (D.measurableSet (n + 1))
      (D.nested n hn) (D.increment n hn) (D.loss n hn)).trans (ih (Nat.le_of_succ_le hn))

/-- Combine schedules pointwise. Each point need only reach the target
score on one schedule. The right side uses a common enclosing set. -/
theorem tail {k : ℕ} {S U : Set X} {b : ℝ} (D : Fin k → Schedule μ t)
    (ht : 0 ≤ t) (hS : MeasurableSet S) (hU : ∀ i, (D i).domain 0 ⊆ U)
    (hreach : ∀ x ∈ S, ∃ i, x ∈ (D i).domain (D i).length ∧
      b ≤ (D i).score (D i).length x) :
    ENNReal.ofReal (Real.exp (t * b)) * μ S ≤ (k : ℝ≥0∞) * μ U := by
  let W (i : Fin k) := ((D i).domain (D i).length).indicator
    (weight t ((D i).score (D i).length))
  have hW (i : Fin k) : Measurable (W i) :=
    (measurable_weight ((D i).measurable _)).indicator ((D i).measurableSet _)
  calc
    _ = ∫⁻ _ in S, ENNReal.ofReal (Real.exp (t * b)) ∂μ := (setLIntegral_const ..).symm
    _ ≤ ∫⁻ x in S, ∑ i, W i x ∂μ := by
      apply setLIntegral_mono' hS
      intro x hx
      obtain ⟨i, hi, hb⟩ := hreach x hx
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => W j x)
        (fun _ _ => bot_le) (Finset.mem_univ i))
      unfold W
      rw [indicator_of_mem hi]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb ht))
    _ ≤ ∫⁻ x, ∑ i, W i x ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∑ i, ∫⁻ x, W i x ∂μ := lintegral_finsetSum _ (fun i _ => hW i)
    _ ≤ ∑ _ : Fin k, μ U := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold W
      rw [lintegral_indicator ((D i).measurableSet _)]
      exact ((D i).bound ht le_rfl).trans (measure_mono (hU i))
    _ = _ := by simp [nsmul_eq_mul]

/-- A way to establish the loss input of a schedule from a finite cover.
The local inequalities can be tested on larger sets than the active region. -/
theorem loss_of_holes {ι : Type*} (I : Finset ι) {U H : ι → Set X}
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hp : Measurable p) (hq : Measurable q)
    (hcover : {x | p x < q x} ∩ B ⊆ ⋃ i ∈ I, U i)
    (hsub : ∀ i ∈ I, H i ⊆ A \ B)
    (hdis : (I : Set ι).PairwiseDisjoint H) (hm : ∀ i ∈ I, MeasurableSet (H i))
    (hlocal : ∀ i ∈ I, ENNReal.ofReal (Real.exp t - 1) *
      (μ.withDensity (weight t p)) (U i) ≤ (μ.withDensity (weight t p)) (H i)) :
    ENNReal.ofReal (Real.exp t - 1) *
      (∫⁻ x in {x | p x < q x} ∩ B, weight t p x ∂μ) ≤
        ∫⁻ x in A \ B, weight t p x ∂μ := by
  rw [← withDensity_apply _ ((measurableSet_lt hp hq).inter hB),
    ← withDensity_apply _ (hA.diff hB)]
  exact compare_cover I hcover hsub hdis hm hlocal

/-- Polynomial decay of the surviving mass at scale `r`. The hypothesis
bounds the *sum* of scores along the schedules at each point, so the
successful schedule can depend on the point. -/
theorem power_tail {k : ℕ} {S U : Set X} {r σ : ℝ} (D : Fin k → Schedule μ t)
    (ht : 0 ≤ t) (hk : 0 < k) (hr : 0 < r) (hS : MeasurableSet S)
    (hU : ∀ i, (D i).domain 0 ⊆ U) (hend : ∀ i, S ⊆ (D i).domain (D i).length)
    (hsum : ∀ x ∈ S, σ * (-Real.log r) ≤ ∑ i, (D i).score (D i).length x) :
    μ S ≤ ENNReal.ofReal (r ^ (t * σ / k)) * (k : ℝ≥0∞) * μ U := by
  let b := σ * (-Real.log r) / k
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hreach : ∀ x ∈ S, ∃ i, x ∈ (D i).domain (D i).length ∧
      b ≤ (D i).score (D i).length x := by
    intro x hx
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
      (fun i _ => h i (hend i hx))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    unfold b at hlt
    rw [mul_div_cancel₀ _ hk'.ne'] at hlt
    exact (hsum x hx).not_gt hlt
  have h := mul_le_mul_right (tail D ht hS hU hreach)
    (ENNReal.ofReal (r ^ (t * σ / k)))
  have he : ENNReal.ofReal (r ^ (t * σ / k)) * ENNReal.ofReal (Real.exp (t * b)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), Real.rpow_def_of_pos hr,
      ← Real.exp_add, show Real.log r * (t * σ / k) + t * b = 0 by unfold b; ring,
      Real.exp_zero, ENNReal.ofReal_one]
  rwa [← mul_assoc, he, one_mul, ← mul_assoc] at h

end SmoothDynamics.WeightedPlaque
