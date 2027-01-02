/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseFrame
public import SmoothDynamics.RankOne.TransverseFrame
import Mathlib.Tactic.Positivity

/-!
# Uniform transversality after refining the splitting

The bounded rows give a decomposition in the new slope parameters.
Independent direct sums inside each full summand can then be combined
by a dependent sum of the index sets. The argument treats summands of
different dimensions, including zero-dimensional ones.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X : Type*}

section Slopes

variable [MetricSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {R U : ℕ → X → E → E} {J : Fin N → Type*}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]

/-- Columns of the new slice coordinates form a uniformly transverse
frame for the original plaque. -/
theorem Splitting.transverse (P : Splitting R N U) (a : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (C : ∀ i : Fin N, Coordinates (lin (U i.val)) (J i)) :
    TransverseFrame (E := fun _ : X ↦ E) (J := J) (fun i x ↦ a i • (C i).column x) := by
  constructor
  · intro x
    apply assembleFrame_injective J _ _ (fun i ↦ lin (U i.val) x)
    · intro i j z
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl, smul_apply, map_smul, (C i).fixed]
      · rw [ite_eq_right hij, smul_apply, map_smul]
        have he := P.cross x ((C j).column x z) i.val j.val i.isLt j.isLt
          (fun h ↦ hij (Fin.val_injective h))
        rw [(C j).fixed] at he
        rw [he, smul_zero]
    · intro i z w he
      rw [smul_apply, smul_apply, smul_right_inj (ha i).ne'] at he
      exact ((C i).inject x z).symm.trans
        ((congrArg ((C i).row x) he).trans ((C i).inject x w))
  · choose L hL hl using fun i ↦ (C i).lower
    let A := fun i ↦ ‖(a i)⁻¹‖ * L i
    have hn (i) : 0 ≤ A i := mul_nonneg (norm_nonneg _) (hL i).le
    refine ⟨∑ i, A i, Finset.sum_nonneg (fun i _ ↦ hn i), fun x z ↦
      ⟨fun i ↦ (a i)⁻¹ • (C i).row x z, ?_, ?_⟩⟩
    · refine Eq.trans ?_ ((Fin.sum_univ_eq_sum_range (fun i ↦ lin (U i) x z) N).trans
        (P.total x z))
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_apply, map_smul, smul_inv_smul₀ (ha i).ne', (C i).project]
    · intro i
      have hs : A i ≤ ∑ j, A j := Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i)
      apply le_trans _ (mul_le_mul_of_nonneg_right hs (norm_nonneg z))
      rw [norm_smul]
      unfold A
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (((C i).row x).le_opNorm z |>.trans
        (mul_le_mul_of_nonneg_right (hl i x) (norm_nonneg _))) (norm_nonneg _)

end Slopes

section Assemble

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {J : Sigma κ → Type*} [∀ j, NormedAddCommGroup (J j)] [∀ j, NormedSpace ℝ (J j)]
    {T : X → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
    {B : ∀ i x, E i →L[ℝ] T x} {C : ∀ j (_ : X), J j →L[ℝ] E j.1}

/-- Refining each summand of a transverse frame by a transverse frame
gives a transverse frame. -/
theorem assemble (hB : TransverseFrame B)
    (hC : ∀ i : ι, TransverseFrame (E := fun _ : X ↦ E i)
      (J := fun j : κ i ↦ J ⟨i, j⟩) (fun j x ↦ C ⟨i, j⟩ x)) :
    TransverseFrame (J := J) (E := T) (fun j x ↦ (B j.1 x).comp (C j x)) := by
  constructor
  · intro x
    let A (u : ∀ j, J j) (i : ι) := ∑ j, C ⟨i, j⟩ x (u ⟨i, j⟩)
    have he (u : ∀ j, J j) :
        assembleFrame J (fun j ↦ (B j.1 x).comp (C j x)) u =
          assembleFrame E (fun i ↦ B i x) (A u) := by
      rw [assembleFrame_apply, assembleFrame_apply, Fintype.sum_sigma]
      simp only [A, map_sum, ContinuousLinearMap.comp_apply]
    intro u v hu
    rw [he, he] at hu
    have h := hB.independent x hu
    funext j
    obtain ⟨i, j⟩ := j
    have hi : (fun l : κ i ↦ u ⟨i, l⟩) = (fun l : κ i ↦ v ⟨i, l⟩) := by
      apply (hC i).independent x
      rw [assembleFrame_apply, assembleFrame_apply]
      exact congrFun h i
    exact congrFun hi j
  obtain ⟨K, hk, hb⟩ := hB.decompose
  choose L hl hd using fun i ↦ (hC i).decompose
  have hL : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ ↦ hl i
  refine ⟨(∑ i, L i) * K, mul_nonneg hL hk, fun x z ↦ ?_⟩
  obtain ⟨w, hw, hw'⟩ := hb x z
  choose u hu hu' using fun i ↦ hd i x (w i)
  refine ⟨fun j ↦ u j.1 j.2, ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl ?_) hw
    intro i _
    rw [← hu i, map_sum]
    rfl
  · rintro ⟨i, j⟩
    have hi : L i ≤ ∑ k, L k := Finset.single_le_sum (fun k _ ↦ hl k) (Finset.mem_univ i)
    rw [mul_assoc]
    exact (hu' i j).trans (mul_le_mul hi (hw' i) (norm_nonneg _) hL)

end Assemble


end SmoothDynamics.RankOne.Coarse
