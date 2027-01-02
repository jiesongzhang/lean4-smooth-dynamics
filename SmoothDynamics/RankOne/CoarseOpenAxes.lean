/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseExtension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Openness from the restrictions to the two axes

Differentiating the sum of the restrictions identifies the differential
at the origin. No formula away from the coordinate axes is required.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- If the restrictions to the axes sum to a linear isomorphism,
the image of every neighborhood of zero is a neighborhood. -/
theorem open_of_axes (f : V × W → U) (hf : ContDiff ℝ ∞ f)
    (L : (V × W) ≃L[ℝ] U) (hl : ∀ z : V × W, f (z.1, 0) + f (0, z.2) = L z)
    {s : Set (V × W)} (hs : s ∈ 𝓝 0) : f '' s ∈ 𝓝 (f 0) := by
  let := FiniteDimensional.completeSpace ℝ (V × W)
  let A := (ContinuousLinearMap.inl ℝ V W).comp (ContinuousLinearMap.fst ℝ V W)
  let B := (ContinuousLinearMap.inr ℝ V W).comp (ContinuousLinearMap.snd ℝ V W)
  have hsum (z : V × W) : A z + B z = z := by
    exact Prod.ext (add_zero z.1) (zero_add z.2)
  let D := fderiv ℝ f 0
  have h₀ : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt
  have hd : HasFDerivAt f D 0 := (h₀.differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt f D (A 0) := by rw [map_zero]; exact hd
  have hB : HasFDerivAt f D (B 0) := by rw [map_zero]; exact hd
  have hL : HasFDerivAt L (D.comp A + D.comp B) 0 := by
    have he : (fun z ↦ f (A z) + f (B z)) = L := funext hl
    rw [← he]
    exact (hA.comp 0 A.hasFDerivAt).add (hB.comp 0 B.hasFDerivAt)
  have hder : HasFDerivAt f L.toContinuousLinearMap 0 := by
    have he := hL.unique L.toContinuousLinearMap.hasFDerivAt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    have h : D (A z) + D (B z) = L z :=
      congrArg (fun T : (V × W) →L[ℝ] U ↦ T z) he
    rwa [← map_add, hsum] at h
  let c := h₀.toOpenPartialHomeomorph f hder (by simp)
  have ha : (0 : V × W) ∈ c.source := h₀.mem_toOpenPartialHomeomorph_source hder (by simp)
  have hy := c.map_source ha
  have hc : Tendsto c.symm (𝓝 (f 0)) (𝓝 0) := by
    have h := (c.continuousAt_symm hy).tendsto
    rwa [c.left_inv ha] at h
  have hs' : ∀ᶠ y in 𝓝 (f 0), c.symm y ∈ s :=
    hc.eventually (show ∀ᶠ z in 𝓝 (0 : V × W), z ∈ s from hs)
  filter_upwards [hs', c.open_target.mem_nhds hy] with y hys hyt
  exact ⟨c.symm y, hys, c.right_inv hyt⟩

end SmoothDynamics.RankOne.Coarse
