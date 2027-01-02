/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseOrdering

/-!
# Permuting the original projections and their estimates

A permutation of the finite index set acts before transport by the
marking. The same constants in the weight estimate work in any order.
-/

@[expose] public section

open Function Set
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N k : ℕ}

namespace LinearFlag

/-- Reorder the projections with valid indices, leaving all higher
indices unchanged. -/
noncomputable def reorder (L : LinearFlag Z N) (τ : Equiv.Perm (Fin N)) : LinearFlag Z N where
  P i := if hi : i < N then L.P (τ ⟨i, hi⟩).val else L.P i
  cross := by
    intro i j hi hj hij z
    rw [dite_eq_left hi, dite_eq_left hj]
    exact L.cross _ _ (τ ⟨i, hi⟩).isLt (τ ⟨j, hj⟩).isLt
      (fun he ↦ hij (congrArg Fin.val (τ.injective (Fin.ext he)))) z
  total := by
    intro z
    rw [← Fin.sum_univ_eq_sum_range]
    refine Eq.trans ?_ ((Equiv.sum_comp τ (fun i : Fin N ↦ L.P i.val z)).trans
      ((Fin.sum_univ_eq_sum_range (fun i ↦ L.P i z) N).trans (L.total z)))
    apply Finset.sum_congr rfl
    intro i _
    rw [dite_eq_left i.isLt]

theorem reorder_P (L : LinearFlag Z N) (τ : Equiv.Perm (Fin N)) (i : Fin N) :
    (L.reorder τ).P i.val = L.P (τ i).val := by
  simp [reorder, i.isLt]

theorem Preserved.reorder {L : LinearFlag Z N} {B : Z ≃L[ℝ] Z}
    (h : L.Preserved B) (τ : Equiv.Perm (Fin N)) : (L.reorder τ).Preserved B := by
  intro i hi z
  rw [L.reorder_P τ ⟨i, hi⟩]
  exact h _ (τ ⟨i, hi⟩).isLt z

end LinearFlag

theorem WeightBound.reorder {L : LinearFlag Z N}
    {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)}
    {W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ)}
    (h : WeightBound L A W) (τ : Equiv.Perm (Fin N)) :
    WeightBound (L.reorder τ) A (W ∘ τ) := by
  obtain ⟨C, d, hC, he⟩ := h.estimate
  refine ⟨fun i ↦ h.finite (τ i), C, d, hC, fun m i ↦ ?_⟩
  rw [L.reorder_P]
  exact he m (τ i)

universe u

variable {M E H : Type*} {J Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {e : M → Y} {p : M → J → M}

/-- The original leaf, marking and contracting return are fixed while
we reorder the linear projections. -/
noncomputable def Generator.reorder (D : Generator I e p Z N) (τ : Equiv.Perm (Fin N)) :
    Generator I e p Z N :=
  { D with
    flag := D.flag.reorder τ
    preserves := D.preserves.reorder τ }

end SmoothDynamics.RankOne.Coarse
