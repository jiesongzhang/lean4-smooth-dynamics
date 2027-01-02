/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformReturn

/-!
# Uniform smoothness of the comparison on the neutral plaques

The fixed sections are canonical by uniqueness. In their orbit charts
the comparison is the product of the base comparison and the identity
on the marked parameter. We use only uniform smallness and the local
intertwining identities for the original comparison.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι Y V : Type*}
  [NormedAddCommGroup Y]
  [NormedAddCommGroup V]
  {Z : Type*} [NormedAddCommGroup Z]

/-- Uniform versions of the identities over the base and for the return
and vertical action. No differentiability of the comparison is assumed. -/
structure UniformPlaqueComparison (T : ι → Y × V → V) (S : ι → V × (Y × V) → V)
    (T' : ι → Z × V → V) (S' : ι → V × (Z × V) → V)
    (H : ι → Y × V → Z × V) (b : ι → Y → Z) : Prop where
  small : UniformSmall H
  base : UniformNear (fun i z ↦ (H i z).1 = b i z.1)
  intertwines : UniformNear (fun i z ↦ H i (z.1, T i z) = ((H i z).1, T' i (H i z)))
  moves : UniformNear (fun i u ↦ H i (u.2.1, S i u) = ((H i u.2).1, S' i (u.1, H i u.2)))

namespace UniformPlaqueComparison

variable {T : ι → Y × V → V} {S : ι → V × (Y × V) → V}
  {T' : ι → Z × V → V} {S' : ι → V × (Z × V) → V}
  {H : ι → Y × V → Z × V} {b : ι → Y → Z}
  (P : UniformPlaqueComparison T S T' S' H b)

include P

theorem base_zero (i : ι) : b i 0 = 0 := by
  have h := P.base.zero i
  rw [P.small.zero] at h
  exact h.symm

variable [NormedSpace ℝ Y] [NormedSpace ℝ Z] [NormedSpace ℝ V]
  {s : ι → Y → V} {t : ι → Z → V}

/-- Uniqueness on a full product ball identifies the image of the section. -/
theorem maps_section (hs : UniformFixedSection T s) (ht : UniformFixedSection T' t) :
    UniformNear (fun i y ↦ H i (y, s i y) = (b i y, t i (b i y))) := by
  have hg := hs.graph.small (fun i ↦ Prod.ext rfl (hs.zero i))
  refine ((hs.fixed.and (P.base.comp hg)).and
    ((P.intertwines.comp hg).and (ht.unique.comp (P.small.comp hg)))).mono ?_
  rintro i y ⟨⟨hfix, hb⟩, hi, hu⟩
  change H i (y, T i (y, s i y)) = ((H i (y, s i y)).1, T' i (H i (y, s i y))) at hi
  rw [hfix] at hi
  have he := hu (congrArg Prod.snd hi.symm)
  exact Prod.ext hb (he.trans (congrArg (t i) hb))

/-- In the two orbit charts the vertical parameter is unchanged. -/
theorem product_formula (hs : UniformFixedSection T s) (ht : UniformFixedSection T' t) :
    UniformNear (fun i z ↦ H i (sectionChart (S i) (s i) z) =
      sectionChart (S' i) (t i) (b i z.1, z.2)) := by
  have h₁ := hs.orbit_input.small (fun i ↦ by simp [hs.zero])
  have h₂ : UniformSmall (fun _ : ι ↦ (Prod.fst : Y × V → Y)) :=
    (UniformlySmooth.linear (ContinuousLinearMap.fst ℝ Y V)).small (fun _ ↦ rfl)
  refine ((P.moves.comp h₁).and ((P.maps_section hs ht).comp h₂)).mono ?_
  rintro i z ⟨hm, he⟩
  change H i (z.1, S i (z.2, z.1, s i z.1)) =
    ((H i (z.1, s i z.1)).1, S' i (z.2, H i (z.1, s i z.1))) at hm
  rw [he] at hm
  exact hm

/-- Descend smoothness using the zero section of the base projection. -/
theorem base_smooth (hH : UniformlySmooth H) : UniformlySmooth b := by
  have hi : UniformlySmooth (fun _ : ι ↦ fun y : Y ↦ (y, (0 : V))) :=
    UniformlySmooth.linear (ContinuousLinearMap.inl ℝ Y V)
  have hh : UniformlySmooth (fun i y ↦ H i (y, 0)) := hH.comp hi (fun _ ↦ rfl)
  have hz (i) : H i (0, 0) = 0 := P.small.zero i
  exact ((UniformlySmooth.linear (ContinuousLinearMap.fst ℝ Z V)).comp hh hz).congr
    (P.base.comp (hi.small (fun _ ↦ rfl)))

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V]
  {B B' : V →L[ℝ] V}

/-- The fixed-section comparison in Section 6.1 with a common radius
and separate bounds at every derivative order. -/
theorem smooth (A : UniformReturn T S B) (A' : UniformReturn T' S' B')
    (hb : UniformlySmooth b) : UniformlySmooth H := by
  obtain ⟨s, e, hs, he⟩ := A.chart
  obtain ⟨t, ht⟩ := A'.section_exists
  let p := fun i (z : Y × V) ↦ (b i z.1, z.2)
  have hp : UniformlySmooth p :=
    (hb.comp (UniformlySmooth.linear (ContinuousLinearMap.fst ℝ Y V))
      (fun _ ↦ rfl)).prodMk (UniformlySmooth.linear (ContinuousLinearMap.snd ℝ Y V))
  have hp₀ (i) : p i 0 = 0 := Prod.ext (P.base_zero i) rfl
  have hd := ((A'.chart_smooth ht).comp hp hp₀).comp he.smooth he.zero
  have h := (P.product_formula hs ht).comp (he.smooth.small he.zero)
  refine hd.congr ((he.right.and h).mono ?_)
  rintro i x ⟨hx, hh⟩
  rw [hx] at hh
  exact hh.symm

theorem smooth_iff (A : UniformReturn T S B) (A' : UniformReturn T' S' B') :
    UniformlySmooth H ↔ UniformlySmooth b :=
  ⟨P.base_smooth, P.smooth A A'⟩

end UniformPlaqueComparison

end SmoothDynamics.RankOne
