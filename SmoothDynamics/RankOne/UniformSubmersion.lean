/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformLinearCompletion
public import SmoothDynamics.RankOne.UniformInverse
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Uniform submersion coordinates

Complete the quotient by a linear coordinate on each vertical space.
The resulting charts and their inverses have uniform sizes and derivative
bounds. Their first component is the specified quotient.
-/

@[expose] public section

open Filter Function Metric Module Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E Y V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coordinates straightening a family of quotient maps near the origins. -/
structure UniformSubmersionChart (Q : ι → E → Y) (c : ι → E → Y × V)
    (e : ι → Y × V → E) : Prop where
  smooth : UniformlySmooth c
  smoothInv : UniformlySmooth e
  zero : ∀ i, c i 0 = 0
  zeroInv : ∀ i, e i 0 = 0
  left : UniformNear (fun i x ↦ e i (c i x) = x)
  right : UniformNear (fun i z ↦ c i (e i z) = z)
  base : ∀ i x, (c i x).1 = Q i x

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]

/-- Submersion coordinates with all quantitative estimates derived from
pointwise surjectivity and continuity of the plaque derivatives. -/
theorem uniform_submersion_chart [TopologicalSpace ι] [CompactSpace ι]
    (hd : finrank ℝ E = finrank ℝ Y + finrank ℝ V)
    {Q : ι → E → Y} (hq : ContinuousPlaqueDerivatives Q) (hz : ∀ i, Q i 0 = 0)
    (hs : ∀ i, Surjective (fderiv ℝ (Q i) 0)) :
    ∃ (c : ι → E → Y × V) (e : ι → Y × V → E), UniformSubmersionChart Q c e := by
  obtain ⟨R, K, hK, hR, hl⟩ := uniform_linear_completion hd hq.differential hs
  let c := fun i x ↦ (Q i x, R i x)
  have hc : UniformlySmooth c := hq.smooth.prodMk (UniformlySmooth.linear_family R hK hR)
  have hc₀ (i) : c i 0 = 0 := Prod.ext (hz i) (map_zero _)
  let A := (LinearEquiv.ofFinrankEq E (Y × V) (hd.trans finrank_prod.symm)).toContinuousLinearEquiv
  have ha := UniformlySmooth.linear (ι := ι) A.symm.toContinuousLinearMap
  have ha₀ (_ : ι) : A.symm 0 = 0 := map_zero _
  let g := fun i ↦ A.symm ∘ c i
  have hg : UniformlySmooth g := ha.comp hc hc₀
  have hg₀ (i) : g i 0 = 0 := by simp [g, hc₀]
  let M := max 1 ‖A.toContinuousLinearMap‖
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  have hb (i v) : ‖v‖ ≤ K * M * ‖fderiv ℝ (g i) 0 v‖ := by
    have hd := (A.symm.toContinuousLinearMap.hasFDerivAt).comp 0
      (((hq.smooth.at_zero i).differentiableAt (by simp)).hasFDerivAt.prodMk (R i).hasFDerivAt)
    have hw : HasFDerivAt (g i) _ 0 := hd
    rw [hw.fderiv, mul_assoc]
    refine (hl i v).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    have h := A.toContinuousLinearMap.le_of_opNorm_le (show ‖A.toContinuousLinearMap‖ ≤ M
      from le_max_right _ _) (A.symm (fderiv ℝ (Q i) 0 v, R i v))
    rw [ContinuousLinearEquiv.coe_coe, A.apply_symm_apply] at h
    exact h
  obtain ⟨u, hu⟩ := hg.local_inverse hg₀ (mul_pos hK hM) hb
  refine ⟨c, fun i ↦ u i ∘ A.symm, hc, hu.smooth.comp ha ha₀, hc₀, ?_, hu.left, ?_, fun _ _ ↦ rfl⟩
  · intro i
    simp only [comp_apply, map_zero, hu.zero]
  exact (hu.right.comp (ha.small ha₀)).mono fun _ _ h ↦ A.symm.injective h

end SmoothDynamics.RankOne
