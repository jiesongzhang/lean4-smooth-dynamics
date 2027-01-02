/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CurveFrame
public import SmoothDynamics.RankOne.UniformComposition
import SmoothDynamics.RankOne.JetTaylor
import Mathlib.Tactic.Choose

/-!
# Smoothness along constant and neutral curves

The pullback is constant on the curves of nonzero sign. On a neutral
curve it equals a fixed smooth transverse coordinate evaluated on a
uniformly smooth comparison curve. Only the images of these latter curves
need to stay in the compact part of the reference plaque.
-/

@[expose] public section

open Function Metric Set
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E P B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]

namespace UniformlySmooth

/-- A fixed smooth map on the compact range of a family preserves its
uniform bounds. The family need not map the origin to the origin. -/
theorem comp_on_compact {g : ι → E → P} {u : P → B} {K : Set P}
    (hg : UniformlySmooth g) (hK : IsCompact K) (hu : ∀ p ∈ K, ContDiffAt ℝ ∞ u p)
    (hrange : UniformNear fun i t ↦ g i t ∈ K) : UniformlySmooth (fun i ↦ u ∘ g i) := by
  obtain ⟨A, hA, ha⟩ := compact_derivative_bounds hK hu
  obtain ⟨r, hr, hd, hb⟩ := hg.bounds
  obtain ⟨s, hs, hm⟩ := hrange
  have hd' {i x} (hx : x ∈ ball (0 : E) (min r s)) :=
    hd i x (ball_subset_ball (min_le_left _ _) hx)
  have hm' {i x} (hx : x ∈ ball (0 : E) (min r s)) :=
    hm i x (ball_subset_ball (min_le_right _ _) hx)
  refine ⟨min r s, lt_min hr hs, fun i x hx ↦
    ((hu _ (hm' (i := i) hx)).comp x (hd' hx)).contDiffWithinAt, fun k ↦ ?_⟩
  choose C _ hc using hb
  let D := ∑ p : OrderedFinpartition k, A p.length * ∏ j, C (p.partSize j)
  refine ⟨max 1 D, lt_max_of_lt_left zero_lt_one, fun i x hx ↦ ?_⟩
  refine (chain_rule_norm_sum k (hu _ (hm' (i := i) hx)) (hd' hx)).trans
    (le_max_of_le_right (Finset.sum_le_sum ?_))
  intro p _
  apply mul_le_mul (ha _ _ (hm' hx)) _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hA _)
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
    hc _ i x (ball_subset_ball (min_le_left _ _) hx)

/-- A bounded family of constant maps is uniformly smooth. -/
theorem constants {b : ι → B} {C : ℝ} (hb : ∀ i, ‖b i‖ ≤ C) :
    UniformlySmooth (fun i (_ : E) ↦ b i) := by
  refine ⟨1, zero_lt_one, fun i ↦ contDiff_const.contDiffOn, fun k ↦
    ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun i x _ ↦ ?_⟩⟩
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact le_max_of_le_right (hb i)
  | succ k =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact le_max_of_le_left zero_le_one

/-- Uniform estimates on two classes of curves give uniform estimates on
their union. -/
theorem cases {f : ι → E → B} (p : ι → Prop)
    (h : UniformlySmooth fun i : {i // p i} ↦ f i.1)
    (k : UniformlySmooth fun i : {i // ¬p i} ↦ f i.1) : UniformlySmooth f := by
  obtain ⟨r, hr, hd, hb⟩ := h
  obtain ⟨s, hs, kd, kb⟩ := k
  refine ⟨min r s, lt_min hr hs, ?_, fun j ↦ ?_⟩
  · intro i
    by_cases hi : p i
    · exact (hd ⟨i, hi⟩).mono (ball_subset_ball (min_le_left _ _))
    · exact (kd ⟨i, hi⟩).mono (ball_subset_ball (min_le_right _ _))
  obtain ⟨A, hA, ha⟩ := hb j
  obtain ⟨B, _, hb'⟩ := kb j
  refine ⟨max A B, lt_max_of_lt_left hA, fun i t ht ↦ ?_⟩
  by_cases hi : p i
  · exact le_max_of_le_left (ha ⟨i, hi⟩ t (ball_subset_ball (min_le_left _ _) ht))
  · exact le_max_of_le_right (hb' ⟨i, hi⟩ t (ball_subset_ball (min_le_right _ _) ht))

end UniformlySmooth

/-- The two kinds of estimates used for a transverse coordinate in §3.6.
The index `a` includes both the center and the direction. -/
theorem SpanningCurves.along_of_comparisons {U : Set E} {d : ℕ} (G : SpanningCurves U d)
    {f : E → B} {C : ℝ} (hb : ∀ x ∈ U, ‖f x‖ ≤ C) {u : P → B} {K : Set P}
    (hK : IsCompact K) (hu : ∀ p ∈ K, ContDiffAt ℝ ∞ u p)
    {g : U × Fin d → ℝ → P} (hg : UniformlySmooth g) {r : ℝ} (hr : 0 < r)
    (he : ∀ a : U × Fin d,
      (∀ t ∈ ball (0 : ℝ) r, f (G.arc a.1 a.2 t) = f a.1) ∨
      (∀ t ∈ ball (0 : ℝ) r, g a t ∈ K ∧ f (G.arc a.1 a.2 t) = u (g a t))) :
    G.Along f := by
  let p := fun a : U × Fin d ↦ ∀ t ∈ ball (0 : ℝ) r, f (G.arc a.1 a.2 t) = f a.1
  apply UniformlySmooth.cases p
  · have hc : UniformlySmooth (fun a : {a // p a} ↦ fun _ : ℝ ↦ f a.1.1) :=
      UniformlySmooth.constants fun a ↦ hb a.1.1 a.1.1.property
    exact hc.congr ⟨r, hr, fun a t ht ↦ (a.property t ht).symm⟩
  · have hn (a : {a // ¬p a}) := (he a.1).resolve_left a.property
    have hs := (hg.reindex (fun a : {a // ¬p a} ↦ a.1)).comp_on_compact hK hu
      ⟨r, hr, fun a t ht ↦ (hn a t ht).1⟩
    exact hs.congr ⟨r, hr, fun a t ht ↦ (hn a t ht).2.symm⟩

end SmoothDynamics.RankOne
