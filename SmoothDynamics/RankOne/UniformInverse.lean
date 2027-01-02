/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformHalfInverse
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Choose

/-!
# Uniform inversion with a lower bound on the differential

Normalize by the inverse differential at the origin. For a map over
the identity of the base, a lower bound in the vertical directions
suffices. The horizontal part of the derivative is controlled by the
given smoothness estimates.
-/

@[expose] public section

open Metric Set
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem inverse_linear [FiniteDimensional ℝ E]
    (L : E →L[ℝ] E) {K : ℝ} (hK : 0 < K) (h : ∀ v, ‖v‖ ≤ K * ‖L v‖) :
    ∃ A : E ≃L[ℝ] E, (∀ v, A v = L v) ∧ ‖A.symm.toContinuousLinearMap‖ ≤ K := by
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hx' := h x
    rw [hx, norm_zero, mul_zero] at hx'
    exact norm_eq_zero.mp (le_antisymm hx' (norm_nonneg _))
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv
  refine ⟨A, fun _ ↦ rfl, ContinuousLinearMap.opNorm_le_bound _ hK.le (fun y ↦ ?_)⟩
  have hb : ‖A.symm y‖ ≤ K * ‖A (A.symm y)‖ := h _
  rw [A.apply_symm_apply] at hb
  exact hb

/-- A uniform lower bound at the origins provides smooth inverses on common balls. -/
theorem UniformlySmooth.local_inverse [FiniteDimensional ℝ E] {f : ι → E → E}
    (hf : UniformlySmooth f) (hz : ∀ i, f i 0 = 0)
    {K : ℝ} (hK : 0 < K) (hl : ∀ i v, ‖v‖ ≤ K * ‖fderiv ℝ (f i) 0 v‖) :
    ∃ e, UniformLocalInverse f e := by
  choose A hA hA' using fun i ↦ inverse_linear (fderiv ℝ (f i) 0) hK (hl i)
  let L := fun i ↦ (A i).symm.toContinuousLinearMap
  have hL := UniformlySmooth.linear_family L hK hA'
  let g := fun i ↦ L i ∘ f i
  have hg : UniformlySmooth g := hL.comp hf hz
  have hg₀ (i) : g i 0 = 0 := by simp [g, hz]
  have hn (i) : fderiv ℝ (g i) 0 = ContinuousLinearMap.id ℝ E := by
    have hd := (L i).hasFDerivAt.comp 0 ((hf.at_zero i).differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ (g i) 0 = _ from hd.fderiv]
    ext x
    change (A i).symm (fderiv ℝ (f i) 0 x) = x
    rw [← hA, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨e, he⟩ := hg.inverse_of_normalized hg₀ hn
  have hL₀ (i) : L i 0 = 0 := map_zero _
  refine ⟨fun i ↦ e i ∘ L i, he.smooth.comp hL hL₀, ?_, he.left, ?_⟩
  · intro i
    simp only [Function.comp_apply, hL₀, he.zero]
  exact (he.right.comp (hL.small hL₀)).mono fun i _ h ↦ (A i).symm.injective h

variable {Y V : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem triangular_lower (L : Y × V →L[ℝ] V)
    {K M : ℝ} (hK : 0 < K) (hM : 0 < M) (hL : ‖L‖ ≤ M)
    (hl : ∀ v, ‖v‖ ≤ K * ‖L (0, v)‖) (z : Y × V) :
    ‖z‖ ≤ max 1 (K * (1 + M)) * ‖(z.1, L z)‖ := by
  let a := ‖(z.1, L z)‖
  have hy : ‖z.1‖ ≤ a := le_max_left _ _
  have ht : ‖L z‖ ≤ a := le_max_right _ _
  have hb : ‖L (z.1, 0)‖ ≤ M * a := by
    refine (L.le_of_opNorm_le hL _).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
    simpa only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using hy
  have hv : ‖L (0, z.2)‖ ≤ (1 + M) * a := by
    have he : ((0, z.2) : Y × V) = z - (z.1, 0) := by ext <;> simp
    rw [he, map_sub, add_mul, one_mul]
    exact (norm_sub_le ..).trans (add_le_add ht hb)
  rw [Prod.norm_def, max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
  refine max_le_max hy ((hl z.2).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hv hK.le

/-- A quantitative inverse theorem for maps preserving the base projection. -/
theorem UniformlySmooth.inverse_over_base [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]
    {f : ι → Y × V → V} (hf : UniformlySmooth f) (hz : ∀ i, f i 0 = 0)
    {K : ℝ} (hK : 0 < K) (hl : ∀ i v, ‖v‖ ≤ K * ‖fderiv ℝ (f i) 0 (0, v)‖) :
    ∃ e, UniformLocalInverse (fun i z ↦ (z.1, f i z)) e := by
  obtain ⟨M, hM, hb⟩ := hf.fderiv_zero
  have h : UniformlySmooth (fun i z ↦ (z.1, f i z)) :=
    (UniformlySmooth.linear (ContinuousLinearMap.fst ℝ Y V)).prodMk hf
  refine h.local_inverse (fun i ↦ Prod.ext rfl (hz i))
    (show 0 < max 1 (K * (1 + M)) from lt_max_of_lt_left zero_lt_one) ?_
  intro i z
  have hd : HasFDerivAt (fun z ↦ (z.1, f i z))
      ((ContinuousLinearMap.fst ℝ Y V).prod (fderiv ℝ (f i) 0)) 0 :=
    hasFDerivAt_fst.prodMk ((hf.at_zero i).differentiableAt (by simp)).hasFDerivAt
  rw [hd.fderiv]
  exact triangular_lower _ hK hM (hb i) (hl i) z

end SmoothDynamics.RankOne
