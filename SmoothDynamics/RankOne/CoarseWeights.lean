/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator estimates along approximations to a ray

A bounded error in the lattice parameter changes the exponential
estimate by a fixed factor. The dominant weight on a block may
depend on the lattice element.
-/

@[expose] public section

open Set Multiplicative

namespace SmoothDynamics.RankOne.Coarse

variable {k N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def latticePoint (m : Fin k → ℤ) : Fin k → ℝ := fun i ↦ (m i : ℝ)

theorem latticePoint_neg (m : Fin k → ℤ) : latticePoint (-m) = -latticePoint m := by
  ext i
  simp [latticePoint]

theorem latticePoint_nsmul (n : ℕ) (m : Fin k → ℤ) :
    latticePoint (n • m) = (n : ℝ) • latticePoint m := by
  ext i
  simp [latticePoint]

/-- A polynomial loss times the largest weight on each block. -/
structure WeightBound (L : LinearFlag Z N) (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z))
    (W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ)) : Prop where
  finite : ∀ i, (W i).Finite
  estimate : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ (m : Fin k → ℤ) (i : Fin N),
    ∃ φ ∈ W i, ‖(A (ofAdd m)).toContinuousLinearMap.comp (L.P i.val)‖ ≤
      C * (1 + ‖latticePoint m‖) ^ d * Real.exp (φ (latticePoint m))

namespace WeightBound

variable {L : LinearFlag Z N} {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)}
    {W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ)} (h : WeightBound L A W)

include h in
/-- Simultaneous in the slope index and the exponential rate. -/
theorem along {v : Fin k → ℝ} {r : ℝ} (hr : 0 ≤ r) {m : ℕ → Fin k → ℤ}
    (hm : ∀ n, ‖latticePoint (m n) - (n : ℝ) • v‖ ≤ r) :
    ∃ (B : ℝ) (d : ℕ), 0 ≤ B ∧ ∀ (i : Fin N) (c : ℝ), (∀ φ ∈ W i, φ v ≤ c) →
      ∀ n, ‖(A (ofAdd (m n))).toContinuousLinearMap.comp (L.P i.val)‖ ≤
        B * (1 + (n : ℝ)) ^ d * Real.exp c ^ n := by
  obtain ⟨K, hK⟩ := ((finite_iUnion h.finite).image (fun φ ↦ ‖φ‖)).bddAbove
  obtain ⟨C, d, hC, he⟩ := h.estimate
  refine ⟨C * (1 + r + ‖v‖) ^ d * Real.exp (K * r), d, by positivity, ?_⟩
  intro i c hv n
  obtain ⟨φ, hφ, hest⟩ := he (m n) i
  have hk : ‖φ‖ ≤ K := hK (mem_image_of_mem _ (mem_iUnion_of_mem i hφ))
  have hp : 1 + ‖latticePoint (m n)‖ ≤ (1 + r + ‖v‖) * (1 + (n : ℝ)) := by
    have ht := (norm_le_norm_sub_add (latticePoint (m n)) ((n : ℝ) • v)).trans
      (add_le_add_left (hm n) _)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at ht
    nlinarith [norm_nonneg v, mul_nonneg hr (Nat.cast_nonneg (α := ℝ) n)]
  have hq : φ (latticePoint (m n)) ≤ K * r + (n : ℝ) * c := by
    have hb := (φ.le_opNorm (latticePoint (m n) - (n : ℝ) • v)).trans
      ((mul_le_mul_of_nonneg_left (hm n) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hk hr))
    rw [map_sub, map_smul, smul_eq_mul, Real.norm_eq_abs] at hb
    linarith only [(le_abs_self _).trans hb,
      mul_le_mul_of_nonneg_left (hv φ hφ) (Nat.cast_nonneg n)]
  refine hest.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hp d) hC) (Real.exp_le_exp.mpr hq)
    (Real.exp_pos _).le (by positivity)).trans ?_)
  rw [mul_pow, Real.exp_add, Real.exp_nat_mul]
  exact le_of_eq (by ring)

include h in
/-- The projected wall estimates follow from the signs on the tail and
vanishing on the endpoint. The parameter errors only need to be bounded. -/
theorem wall {v : Fin k → ℝ} {r c : ℝ} (hr : 0 ≤ r) {m : ℕ → Fin k → ℤ}
    (hm : ∀ n, ‖latticePoint (m n) - (n : ℝ) • v‖ ≤ r) (i : Fin N)
    (hc : c < 0) (hi : ∀ φ ∈ W i, φ v = 0)
    (ht : ∀ j : Fin N, i < j → ∀ φ ∈ W j, φ v ≤ c) :
    WallBounds L i (fun n ↦ A (ofAdd (m n))) := by
  obtain ⟨B, d, hB, hb⟩ := h.along hr hm
  have hn (n : ℕ) : ‖latticePoint (-(m n)) - (n : ℝ) • (-v)‖ ≤ r := by
    rw [latticePoint_neg, smul_neg, neg_sub_neg, norm_sub_rev]
    exact hm n
  obtain ⟨B', d', hB', hb'⟩ := h.along (m := fun n ↦ -(m n)) hr hn
  constructor
  · refine ⟨B + B', max d d', add_nonneg hB hB', fun n ↦ ?_⟩
    have h₁ := hb i 0 (fun φ hφ ↦ (hi φ hφ).le) n
    have h₂ := hb' i 0 (by intro φ hφ; rw [map_neg, hi φ hφ, neg_zero]) n
    rw [Real.exp_zero, one_pow, mul_one] at h₁
    rw [Real.exp_zero, one_pow, mul_one, ofAdd_neg, map_inv] at h₂
    have hl : 1 ≤ 1 + (n : ℝ) := by simp
    rw [add_mul]
    exact add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_left d d')) hB))
      (h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_right d d')) hB'))
  · exact ⟨B, Real.exp c, d, (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr hc,
      fun n j hj hN ↦ hb ⟨j, hN⟩ c (ht _ hj) n⟩

end WeightBound

end SmoothDynamics.RankOne.Coarse
