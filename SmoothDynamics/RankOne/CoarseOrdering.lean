/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseLattice
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Choosing and ordering the slopes

Normalize one weight from each class to take the value minus one on
the contracting element. Avoid the kernels of all pairwise differences
and order the resulting slopes by a permutation of the classes.
-/

@[expose] public section

open Function Set

namespace SmoothDynamics.RankOne.Coarse

section Avoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite family of nonzero linear forms is simultaneously nonzero
somewhere. On adding a new form one avoids finitely many parameters
on an affine line. -/
theorem avoid_kernels {s : Set (E →L[ℝ] ℝ)} (hs : s.Finite)
    (hn : ∀ φ ∈ s, φ ≠ 0) : ∃ w : E, ∀ φ ∈ s, φ w ≠ 0 := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert φ s _ hs ih =>
    obtain ⟨w, hw⟩ := ih (fun ψ hψ ↦ hn ψ (mem_insert_of_mem _ hψ))
    obtain ⟨v, hv⟩ : ∃ v : E, φ v ≠ 0 := by
      by_contra! h
      exact hn φ (mem_insert _ _) (ContinuousLinearMap.ext h)
    obtain ⟨t, ht⟩ := ((hs.insert φ).image (fun ψ ↦ -(ψ w) / ψ v)).exists_notMem
    refine ⟨w + t • v, fun ψ hψ he ↦ ht ⟨ψ, hψ, ?_⟩⟩
    rw [map_add, map_smul, smul_eq_mul] at he
    have hv' : ψ v ≠ 0 := by
      intro hz
      rcases mem_insert_iff.mp hψ with rfl | hψ
      · exact hv hz
      rw [hz, mul_zero, add_zero] at he
      exact hw ψ hψ he
    exact (div_eq_iff hv').mpr (by linarith only [he])

/-- Two negative weights have the same normalization precisely when
they differ by a positive factor. -/
private theorem proportional_of_normalized {a : E} {φ ψ : E →L[ℝ] ℝ}
    (hφ : φ a < 0) (hψ : ψ a < 0)
    (h : (-(φ a))⁻¹ • φ = (-(ψ a))⁻¹ • ψ) :
    ∃ t : ℝ, 0 < t ∧ ψ = t • φ := by
  refine ⟨-(ψ a) * (-(φ a))⁻¹, mul_pos (neg_pos.mpr hψ) (inv_pos.mpr (neg_pos.mpr hφ)), ?_⟩
  rw [← smul_smul, h, smul_inv_smul₀ (neg_ne_zero.mpr hψ.ne)]

/-- Distinct negative rays can be ordered by an auxiliary vector.
No lower bound on the number of classes is needed. -/
theorem exists_slope_order {N : ℕ} (W : Fin N → Set (E →L[ℝ] ℝ)) (a : E)
    (hne : ∀ i, (W i).Nonempty) (ha : ∀ i, ∀ φ ∈ W i, φ a < 0)
    (hp : ∀ i, ∀ φ ∈ W i, ∀ ψ ∈ W i, ∃ t : ℝ, 0 < t ∧ ψ = t • φ)
    (hs : ∀ i j, i ≠ j → ∀ φ ∈ W i, ∀ ψ ∈ W j, ∀ t : ℝ, 0 < t → ψ ≠ t • φ) :
    ∃ (τ : Equiv.Perm (Fin N)) (w : E) (s : Fin N → ℝ), StrictAnti s ∧
      ∀ i, ∀ φ ∈ W (τ i), φ w + s i * φ a = 0 := by
  choose f hf using hne
  let u (i) := (-(f i a))⁻¹ • f i
  have hu : Injective u := by
    intro i j he
    by_contra hij
    obtain ⟨t, ht, h⟩ := proportional_of_normalized (ha i _ (hf i)) (ha j _ (hf j)) he
    exact hs i j hij _ (hf i) _ (hf j) t ht h
  let F := fun p : {p : Fin N × Fin N // p.1 ≠ p.2} ↦ u p.val.1 - u p.val.2
  have hF : ∀ φ ∈ range F, φ ≠ 0 := by
    rintro _ ⟨p, rfl⟩ he
    exact p.property (hu (sub_eq_zero.mp he))
  obtain ⟨w, hw⟩ := avoid_kernels (finite_range F) hF
  let r (i) := u i w
  have hr : Injective r := by
    intro i j he
    by_contra hij
    apply hw _ (mem_range_self (f := F) ⟨(i, j), hij⟩)
    change (u i - u j) w = 0
    rw [ContinuousLinearMap.sub_apply]
    exact sub_eq_zero.mpr he
  let τ := Tuple.sortDesc r
  refine ⟨τ, w, r ∘ τ, ?_, ?_⟩
  · intro i j hij
    exact lt_of_le_of_ne (Tuple.antitone_sortDesc r hij.le)
      (fun he ↦ hij.ne (τ.injective (hr he.symm)))
  · intro i φ hφ
    have he : r (τ i) * (-(f (τ i) a)) = f (τ i) w := by
      change ((-(f (τ i) a))⁻¹ * f (τ i) w) * (-(f (τ i) a)) = _
      rw [mul_right_comm, inv_mul_cancel₀ (neg_ne_zero.mpr (ha _ _ (hf (τ i))).ne), one_mul]
    rw [mul_neg] at he
    obtain ⟨t, _, rfl⟩ := hp (τ i) _ (hf (τ i)) φ hφ
    simp only [Function.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← he, mul_neg, mul_left_comm (r (τ i)) t, neg_add_cancel]

end Avoid

end SmoothDynamics.RankOne.Coarse
