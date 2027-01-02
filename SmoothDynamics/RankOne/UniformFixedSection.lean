/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformInverse
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# A uniform section of fixed points

Invert the map consisting of the base projection and the displacement.
The two inverse identities give existence on a common base ball and
uniqueness on a common ball in the full product.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι Y V : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The section through the origins and the two uniform neighborhoods on
which it parametrizes the fixed points. -/
structure UniformFixedSection (T : ι → Y × V → V) (s : ι → Y → V) : Prop where
  zero : ∀ i, s i 0 = 0
  smooth : UniformlySmooth s
  fixed : UniformNear (fun i y ↦ T i (y, s i y) = s i y)
  unique : UniformNear (fun i z ↦ T i z = z.2 → z.2 = s i z.1)

variable {T : ι → Y × V → V} {s : ι → Y → V}

/-- The graph of the section in the product. -/
theorem UniformFixedSection.graph (h : UniformFixedSection T s) :
    UniformlySmooth (fun i y ↦ (y, s i y)) :=
  (UniformlySmooth.linear (ContinuousLinearMap.id ℝ Y)).prodMk h.smooth

/-- Inputs for moving the section through the marked vertical parameter. -/
theorem UniformFixedSection.orbit_input (h : UniformFixedSection T s) :
    UniformlySmooth (fun i (z : Y × V) ↦ (z.2, z.1, s i z.1)) := by
  have hf : UniformlySmooth (fun _ : ι ↦ (Prod.fst : Y × V → Y)) :=
    UniformlySmooth.linear (ContinuousLinearMap.fst ℝ Y V)
  exact (UniformlySmooth.linear (ContinuousLinearMap.snd ℝ Y V)).prodMk
    (h.graph.comp hf (fun _ ↦ rfl))

/-- A lower bound on the vertical displacement derivative suffices, with
no smallness or contraction hypothesis on the return. -/
theorem UniformlySmooth.fixed_section [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]
    (hT : UniformlySmooth T) (h0 : ∀ i, T i 0 = 0) {K : ℝ} (hK : 0 < K)
    (hl : ∀ i v, ‖v‖ ≤ K * ‖v - fderiv ℝ (T i) 0 (0, v)‖) :
    ∃ s, UniformFixedSection T s := by
  let F := fun i (z : Y × V) ↦ z.2 - T i z
  have hf : UniformlySmooth F :=
    (UniformlySmooth.linear (ContinuousLinearMap.snd ℝ Y V)).sub hT
  have hz (i) : F i 0 = 0 := by simp [F, h0]
  have hv (i v) : ‖v‖ ≤ K * ‖fderiv ℝ (F i) 0 (0, v)‖ := by
    have hd : HasFDerivAt (F i) (ContinuousLinearMap.snd ℝ Y V - fderiv ℝ (T i) 0) 0 :=
      hasFDerivAt_snd.sub ((hT.at_zero i).differentiableAt (by simp)).hasFDerivAt
    rw [hd.fderiv]
    exact hl i v
  obtain ⟨e, he⟩ := hf.inverse_over_base hz hK hv
  have hi : UniformlySmooth (fun _ : ι ↦ fun y : Y ↦ (y, (0 : V))) :=
    UniformlySmooth.linear (ContinuousLinearMap.inl ℝ Y V)
  have hd : UniformlySmooth (fun i y ↦ e i (y, 0)) := he.smooth.comp hi (fun _ ↦ rfl)
  have he₀ (i) : e i (0, 0) = 0 := he.zero i
  refine ⟨fun i y ↦ (e i (y, 0)).2, fun i ↦ congrArg Prod.snd (he₀ i),
    (UniformlySmooth.linear (ContinuousLinearMap.snd ℝ Y V)).comp hd he₀, ?_, ?_⟩
  · refine (he.right.comp (hi.small (fun _ ↦ rfl))).mono ?_
    intro i y hy
    change ((e i (y, 0)).1, F i (e i (y, 0))) = (y, 0) at hy
    obtain ⟨hb, hv⟩ := Prod.ext_iff.mp hy
    have hh : (y, (e i (y, 0)).2) = e i (y, 0) := Prod.ext hb.symm rfl
    rw [hh]
    exact (sub_eq_zero.mp hv).symm
  · refine he.left.mono ?_
    intro i z heq hfix
    change e i (z.1, z.2 - T i z) = z at heq
    rw [hfix, sub_self] at heq
    exact congrArg Prod.snd heq.symm

end SmoothDynamics.RankOne
