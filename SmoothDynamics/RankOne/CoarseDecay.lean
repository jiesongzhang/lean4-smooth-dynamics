/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseTail
public import SmoothDynamics.RankOne.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing from model operator bounds to the two wall estimates

Polynomial losses in the contracted directions are absorbed by
increasing the geometric ratio. Only slopes after the chosen endpoint
contribute to the difference on the remaining parent.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

/-- An exponential estimate with a polynomial loss implies a strict
geometric estimate. -/
theorem geometric_of_weighted (C : ℝ) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ r < 1 ∧
      ∀ n : ℕ, C * (1 + (n : ℝ)) ^ d * t ^ n ≤ B * r ^ n := by
  obtain ⟨r, h₁, h₂⟩ := exists_between ht'
  have hr := ht.trans_lt h₁
  obtain ⟨B, hB⟩ := (polynomial_geometric_tendsto C d (div_nonneg ht hr.le)
    ((div_lt_one hr).mpr h₁)).bddAbove_range
  refine ⟨|B|, r, abs_nonneg _, hr, h₂, fun n ↦ (div_le_iff₀ (pow_pos hr n)).mp ?_⟩
  rw [mul_div_assoc, ← div_pow]
  exact le_trans (hB (mem_range_self n)) (le_abs_self _)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}
    {L : LinearFlag Z N} {i : Fin N} {D : ℕ → Z ≃L[ℝ] Z}

/-- Operator estimates on the endpoint in both time directions and
on the strictly slower slopes in the chosen time direction. -/
structure WallBounds (L : LinearFlag Z N) (i : Fin N) (D : ℕ → Z ≃L[ℝ] Z) : Prop where
  endpoint : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n : ℕ,
    ‖(D n).toContinuousLinearMap.comp (L.P i.val)‖ +
      ‖(D n).symm.toContinuousLinearMap.comp (L.P i.val)‖ ≤ C * (1 + (n : ℝ)) ^ d
  later : ∃ (C t : ℝ) (d : ℕ), 0 ≤ t ∧ t < 1 ∧ ∀ n j : ℕ, i.val < j → j < N →
    ‖(D n).toContinuousLinearMap.comp (L.P j)‖ ≤ C * (1 + (n : ℝ)) ^ d * t ^ n

namespace WallBounds

theorem polynomial (h : WallBounds L i D) :
    ∃ d : ℕ, ∀ z : Z, ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      ‖D n (L.P i.val z)‖ + ‖(D n).symm (L.P i.val z)‖ ≤ B * (1 + (n : ℝ)) ^ d := by
  obtain ⟨C, d, hc, he⟩ := h.endpoint
  refine ⟨d, fun z ↦ ⟨C * ‖z‖, by positivity, fun n ↦ ?_⟩⟩
  let A := (D n).toContinuousLinearMap.comp (L.P i.val)
  let B := (D n).symm.toContinuousLinearMap.comp (L.P i.val)
  apply (add_le_add (A.le_opNorm z) (B.le_opNorm z)).trans
  rw [← add_mul, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (he n) (norm_nonneg _)

theorem fast (h : WallBounds L i D) (z : L.remaining i) :
    ∃ C t : ℝ, 0 ≤ C ∧ 0 ≤ t ∧ t < 1 ∧
      ∀ n, ‖D n z.val - D n (L.P i.val z.val)‖ ≤ C * t ^ n := by
  obtain ⟨C, t, d, ht, ht', he⟩ := h.later
  obtain ⟨B, r, hb, hr, hr', hB⟩ := geometric_of_weighted C d ht ht'
  let s := (Finset.range N).erase i.val
  refine ⟨s.card * (B * ‖z.val‖), r, by positivity, hr.le, hr', fun n ↦ ?_⟩
  have heq : D n z.val - D n (L.P i.val z.val) = ∑ j ∈ s, D n (L.P j z.val) := by
    unfold s
    rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr i.isLt), ← map_sum, L.total]
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  have hterm (j) (hj : j ∈ s) : ‖D n (L.P j z.val)‖ ≤ B * r ^ n * ‖z.val‖ := by
    obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
    rcases lt_or_gt_of_ne hne with hji | hij
    · rw [z.property j hji, map_zero, norm_zero]
      positivity
    exact (((D n).toContinuousLinearMap.comp (L.P j)).le_opNorm z.val).trans
      (mul_le_mul_of_nonneg_right ((he n j hij (Finset.mem_range.mp hj')).trans (hB n))
        (norm_nonneg _))
  apply (Finset.sum_le_sum hterm).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

end WallBounds

/-- The model rate can be checked on powers of the original operator
restricted to the slope. Off the slope the test operator vanishes. -/
theorem LinearFlag.spectral_on_slope {T : Z ≃L[ℝ] Z}
    (h : L.Preserved T) {C t : ℝ} {d : ℕ} (ht : 0 ≤ t) (ht' : t < 1)
    (hb : ∀ n : ℕ, 0 < n →
      ‖(T ^ n).toContinuousLinearMap.comp (L.P i.val)‖ ≤ C * (1 + (n : ℝ)) ^ d * t ^ n) :
    gelfandRadius (T.toContinuousLinearMap.comp (L.P i.val)) < 1 := by
  obtain ⟨B, r, hB, hr, hr', hbound⟩ := geometric_of_weighted C d ht ht'
  let A := T.toContinuousLinearMap.comp (L.P i.val)
  have heq (n : ℕ) : A ^ (n + 1) = (T ^ (n + 1)).toContinuousLinearMap.comp (L.P i.val) := by
    induction n with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ n ih =>
      rw [pow_succ' A, ih, pow_succ' T (n + 1)]
      ext z
      change T (L.P i.val ((T ^ (n + 1)) (L.P i.val z))) = T ((T ^ (n + 1)) (L.P i.val z))
      rw [← h.power _ i.val i.isLt, L.fixed i.isLt]
  refine lt_of_le_of_lt (gelfandRadius_le_of_bound (C := 1 + B) hr.le ?_) hr'
  rintro (_ | n)
  · rw [pow_zero, pow_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right hB)
  · rw [show T.toContinuousLinearMap.comp (L.P i.val) = A from rfl, heq]
    exact ((hb _ (Nat.succ_pos n)).trans (hbound _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hr.le _))


end SmoothDynamics.RankOne.Coarse
