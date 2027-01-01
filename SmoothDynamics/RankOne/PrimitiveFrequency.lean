/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth and separation of integral frequencies

A single contracting vector detected by a primitive character suffices
for the sine-series argument. Pullback by the inverse expands the dual
orbit exponentially. No two members can be proportional: primitivity
on the invariant lattice would force their absolute values to agree,
whereas the iterates along the contracting vector tend to zero.

The set of periods `P` is only required to map onto itself. In particular
these estimates require neither a basis of the lattice nor a spectral
decomposition.
-/

@[expose] public section

open Filter Function Real
open scoped Topology

namespace SmoothDynamics.RankOne.Frequency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} {ξ : ℕ → E →L[ℝ] ℝ}
    (hξ : ∀ n x, ξ (n + 1) (T x) = ξ n x)

include hξ

theorem shift (n m : ℕ) (x : E) : ξ (n + m) (T^[m] x) = ξ n x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, iterate_succ_apply', hξ, ih]

theorem eval_iterate (n : ℕ) (x : E) : ξ n (T^[n] x) = ξ 0 x := by
  simpa only [zero_add] using shift hξ 0 n x

/-- One vector of exponential contraction gives a lower bound on the
growth of the full orbit of a dual vector detecting it. -/
theorem growth {x : E} (hx : ξ 0 x ≠ 0) {C δ : ℝ} (hC : 0 < C)
    (hc : ∀ n : ℕ, ‖T^[n] x‖ ≤ C * δ ^ n) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ D * δ ^ n * ‖ξ n‖ := by
  have hp := norm_pos_iff.mpr hx
  refine ⟨C / ‖ξ 0 x‖, div_pos hC hp, fun n => ?_⟩
  have h := (ξ n).le_opNorm (T^[n] x)
  rw [eval_iterate hξ] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hp, one_mul, mul_comm _ ‖ξ n‖]
  exact h.trans (mul_le_mul_of_nonneg_left (hc n) (norm_nonneg _))

variable {P : Set E} (hs : Set.SurjOn T P P)
    (hi : ∀ y ∈ P, ∃ z : ℤ, ξ 0 y = z * (2 * π))

include hs hi

theorem integral (i : ℕ) (y : E) (hy : y ∈ P) : ∃ z : ℤ, ξ i y = z * (2 * π) := by
  obtain ⟨a, ha, rfl⟩ := hs.iterate i hy
  rw [eval_iterate hξ]
  exact hi a ha

theorem periodic (i : ℕ) {a : E} (ha : a ∈ P) (y : E) :
    sin (ξ i (y + a)) = sin (ξ i y) := by
  obtain ⟨z, hz⟩ := integral hξ hs hi i a ha
  rw [map_add, hz, sin_add_int_mul_two_pi]

variable (hm : Set.MapsTo T P P) (hp : ∃ a ∈ P, ξ 0 a = 2 * π)

include hm hp

/-- Proportional frequencies must agree in absolute value. -/
private theorem bound (i j : ℕ) (hc : ∀ a b, ξ i a * ξ j b = ξ j a * ξ i b)
    (b : E) : |ξ i b| ≤ |ξ j b| := by
  obtain ⟨a, ha, h⟩ := hp
  have hi' : ξ i (T^[i] a) = 2 * π := (eval_iterate hξ i a).trans h
  have hj' : ξ j (T^[j] a) = 2 * π := (eval_iterate hξ j a).trans h
  obtain ⟨z, hz⟩ := integral hξ hs hi j _ (hm.iterate i ha)
  have hn : z ≠ 0 := by
    intro he
    have e := hc (T^[i] a) (T^[j] a)
    rw [hi', hj', hz, he, Int.cast_zero, zero_mul, zero_mul] at e
    exact (by positivity : 0 < 2 * π * (2 * π)).ne' e
  have hz' : 1 ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have he := congrArg abs (hc (T^[i] a) b)
  rw [hi', hz, abs_mul, abs_mul ((z : ℝ) * (2 * π)), abs_mul (z : ℝ),
    mul_comm |(z : ℝ)|, mul_assoc] at he
  have hπ : 0 < |2 * π| := by positivity
  rw [mul_left_cancel₀ hπ.ne' he]
  exact le_mul_of_one_le_left (abs_nonneg _) hz'

/-- The dual orbit has pairwise distinct kernels. The dynamical input
here is only convergence of one detected vector to zero. -/
theorem separate {x : E} (hx : ξ 0 x ≠ 0)
    (ht : Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 0)) (i j : ℕ) (hne : j ≠ i) :
    ∃ b, ξ i b = 0 ∧ ξ j b ≠ 0 := by
  by_contra hn
  have hk : ∀ b, ξ i b = 0 → ξ j b = 0 := fun b hb => by
    by_contra he
    exact hn ⟨b, hb, he⟩
  have hc (a b : E) : ξ i a * ξ j b = ξ j a * ξ i b := by
    have hz : ξ i (ξ i a • b - ξ i b • a) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have he := hk _ hz
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at he
    exact he.trans (mul_comm _ _)
  have he (b : E) : |ξ i b| = |ξ j b| :=
    le_antisymm (bound hξ hs hi hm hp i j hc b)
      (bound hξ hs hi hm hp j i (fun a b => (hc a b).symm) b)
  obtain ⟨m, d, hd, hd'⟩ : ∃ m d : ℕ, 0 < d ∧ ∀ b, |ξ m b| = |ξ (m + d) b| := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨j, i - j, Nat.sub_pos_of_lt h, fun b => ?_⟩
      rw [Nat.add_sub_of_le h.le, he]
    · refine ⟨i, j - i, Nat.sub_pos_of_lt h, fun b => ?_⟩
      rw [Nat.add_sub_of_le h.le, he]
  have hperiod (y : E) : |ξ 0 (T^[d] y)| = |ξ 0 y| := by
    have h := hd' (T^[m + d] y)
    rw [eval_iterate hξ, iterate_add_apply, eval_iterate hξ] at h
    exact h
  have his (n : ℕ) : |ξ 0 (T^[d * n] x)| = |ξ 0 x| := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, add_comm, iterate_add_apply, hperiod, ih]
  have hl := (((ξ 0).continuous.tendsto 0).comp ht).abs
  rw [map_zero, abs_zero] at hl
  obtain ⟨n, hn'⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds (abs_pos.mpr hx)))
  exact (his n).not_lt (hn' _ (Nat.le_mul_of_pos_left n hd))

end SmoothDynamics.RankOne.Frequency
