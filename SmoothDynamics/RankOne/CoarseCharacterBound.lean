/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseCharacterProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifying a coarse weight by comparison of growth rates

A character measured on a projected orbit is bounded in every real
direction by the largest weight in the operator estimate. When these
weights belong to one negative ray, the measured character has the
same kernel and orientation.
-/

@[expose] public section

open Filter Function Set Multiplicative Topology

namespace SmoothDynamics.RankOne.Coarse

variable {k N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {L : LinearFlag Z N} {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)}
    {W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ)}

namespace WeightBound

variable (h : WeightBound L A W) {i : Fin N}
    {χ : Multiplicative (Fin k → ℤ) →* ℂ} {l : Z →L[ℝ] ℂ} {z : Z}
    (hne : l (L.P i.val z) ≠ 0)
    (hl : ∀ g, l (A g (L.P i.val z)) = χ g * l (L.P i.val z))

include h hne hl in
/-- A polynomial factor in the operator bound disappears in the comparison
of exponential rates along a rounded ray. -/
theorem character_le (v : Fin k → ℝ) (c : ℝ) (hv : ∀ ψ ∈ W i, ψ v ≤ c) :
    characterWeight χ v ≤ c := by
  by_contra! hlt
  obtain ⟨r, m, hr, _, hm⟩ := round_in_subgroup (⊤ : AddSubgroup (Fin k → ℤ)) v
  obtain ⟨B, d, _, hb⟩ := h.along (m := m) (v := v) hr hm
  let φ := characterWeight χ
  have hp : 0 < Real.exp (-(‖φ‖ * r)) * ‖l (L.P i.val z)‖ :=
    mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hne)
  have ht := polynomial_geometric_tendsto (‖l‖ * B * ‖z‖) d
    (Real.exp_pos (c - φ v)).le (Real.exp_lt_one_iff.mpr (sub_neg.mpr hlt))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  have hφ : -(‖φ‖ * r) + (n : ℝ) * φ v ≤ φ (latticePoint (m n)) := by
    have hs : ‖(n : ℝ) • v - latticePoint (m n)‖ ≤ r := by rw [norm_sub_rev]; exact hm n
    have he := (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    rw [map_sub, map_smul, smul_eq_mul, Real.norm_eq_abs] at he
    linarith only [(le_abs_self _).trans he]
  have hlow : Real.exp (-(‖φ‖ * r)) * ‖l (L.P i.val z)‖ * Real.exp (φ v) ^ n ≤
      ‖l (A (ofAdd (m n)) (L.P i.val z))‖ := by
    rw [hl, norm_mul, ← exp_characterWeight, mul_right_comm, ← Real.exp_nat_mul, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hφ) (norm_nonneg _)
  have hupp : ‖l (A (ofAdd (m n)) (L.P i.val z))‖ ≤
      ‖l‖ * B * ‖z‖ * (1 + (n : ℝ)) ^ d * Real.exp c ^ n := by
    have hh := (((A (ofAdd (m n))).toContinuousLinearMap.comp (L.P i.val)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hb i c hv n) (norm_nonneg _))
    refine ((l.le_opNorm _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))).trans ?_
    exact le_of_eq (by ring)
  have he := (le_div_iff₀ (pow_pos (Real.exp_pos _) n)).mpr (hlow.trans hupp)
  rw [mul_div_assoc, ← div_pow, ← Real.exp_sub] at he
  exact (not_lt_of_ge he) hn

include h hne hl in
/-- A nonzero observation on a common negative slope recovers that slope
up to multiplication by a positive real. -/
theorem character_proportional {a : Fin k → ℝ} (ha : ∀ ψ ∈ W i, ψ a < 0)
    {φ : (Fin k → ℝ) →L[ℝ] ℝ} (hφ : φ ∈ W i)
    (hp : ∀ ψ ∈ W i, ∃ t : ℝ, 0 < t ∧ ψ = t • φ) :
    ∃ t : ℝ, 0 < t ∧ characterWeight χ = t • φ := by
  obtain ⟨c, hc, hh⟩ := negative_ray_bound (W i) (h.finite i) a ha
  have hn : characterWeight χ a < 0 := (h.character_le hne hl a c hh).trans_lt hc
  have hz (v) (hv : φ v = 0) : characterWeight χ v ≤ 0 := by
    apply h.character_le hne hl
    intro ψ hψ
    obtain ⟨t, _, rfl⟩ := hp ψ hψ
    rw [ContinuousLinearMap.smul_apply, hv, smul_zero]
  have he (v) (hv : φ v = 0) : characterWeight χ v = 0 := by
    have hneg := hz (-v) (by rw [map_neg, hv, neg_zero])
    rw [map_neg] at hneg
    exact le_antisymm (hz _ hv) (neg_nonpos.mp hneg)
  refine ⟨characterWeight χ a / φ a, div_pos_of_neg_of_neg hn (ha φ hφ), ?_⟩
  ext v
  have hs := he (v - (φ v / φ a) • a) (by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ha φ hφ).ne, sub_self])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hs
  rw [hs, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

end WeightBound

end SmoothDynamics.RankOne.Coarse
