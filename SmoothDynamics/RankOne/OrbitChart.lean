/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.FixedSection

/-!
# Coordinates given by moving the fixed section

The derivative of the orbit at the origin conjugates the vertical
linear part of the return to the given model. Its kernel condition
therefore reduces to the absence of fixed vectors in the model.
We apply the inverse function theorem a second time to the orbit of
the fixed section. All coordinate changes are local at the origin.
-/

@[expose] public section

open Function Set Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]

/-- The orbit of the origin in the vertical coordinates. -/
def fiberOrbit (S : V × (Y × V) → V) (v : V) : V := S (v, 0)

/-- Local data in submersion coordinates at a fixed point. The action
is only required to identify the return on the orbit of this point. -/
structure VerticalReturn (T : Y × V → V) (S : V × (Y × V) → V)
    (B : V →L[ℝ] V) : Prop where
  smooth : ContDiffAt ℝ ∞ T 0
  move : ContDiffAt ℝ ∞ S 0
  zero : S 0 = 0
  free : Injective (fderiv ℝ (fiberOrbit S) 0)
  covariance : ∀ᶠ v in 𝓝 (0 : V), T (0, fiberOrbit S v) = fiberOrbit S (B v)
  nondegenerate : ∀ v, B v = v → v = 0

namespace VerticalReturn

variable {T : Y × V → V} {S : V × (Y × V) → V} {B : V →L[ℝ] V}
    (A : VerticalReturn T S B)

include A

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
theorem fixed : T 0 = 0 := by
  have hz : fiberOrbit S 0 = 0 := A.zero
  have he := A.covariance.self_of_nhds
  rw [map_zero, hz] at he
  exact he

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
theorem linearization (v : V) :
    fderiv ℝ T 0 (0, fderiv ℝ (fiberOrbit S) 0 v) =
      fderiv ℝ (fiberOrbit S) 0 (B v) := by
  let f := fiberOrbit S
  have hs : ContDiffAt ℝ ∞ f 0 :=
    A.move.comp (0 : V) (contDiffAt_id.prodMk contDiffAt_const)
  have hf := (hs.differentiableAt (by simp)).hasFDerivAt
  have hz : f 0 = 0 := A.zero
  have ht := (A.smooth.differentiableAt (by simp)).hasFDerivAt
  have hu := (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Y) (f 0)).comp 0 hf
  have hd : HasFDerivAt T (fderiv ℝ T 0) (0, f 0) := by rw [hz]; exact ht
  have hl := hd.comp 0 hu
  have hd' : HasFDerivAt f (fderiv ℝ f 0) (B 0) := by rw [map_zero]; exact hf
  have hr := hd'.comp 0 B.hasFDerivAt
  have he := hl.unique (hr.congr_of_eventuallyEq A.covariance)
  exact DFunLike.congr_fun he v

omit [FiniteDimensional ℝ Y] in
theorem vertical_fixed (v : V) (h : fderiv ℝ T 0 (0, v) = v) : v = 0 := by
  have he : Surjective (fderiv ℝ (fiberOrbit S) 0) :=
    (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (fiberOrbit S) 0).toLinearMap)).mp A.free
  obtain ⟨w, rfl⟩ := he v
  rw [A.linearization] at h
  rw [A.nondegenerate w (A.free h), map_zero]

/-- A chart over the base, obtained by applying the vertical action
to the section of fixed points. -/
theorem chart :
    ∃ (s : Y → V) (e : OpenPartialHomeomorph (Y × V) (Y × V)),
      s 0 = 0 ∧ ContDiffAt ℝ ∞ s 0 ∧
      (∀ᶠ y in 𝓝 (0 : Y), T (y, s y) = s y) ∧
      (∀ᶠ z : Y × V in 𝓝 0, T z = z.2 → z.2 = s z.1) ∧
      0 ∈ e.source ∧ (∀ z, e z = (z.1, S (z.2, z.1, s z.1))) ∧
      e 0 = 0 ∧ ContDiffAt ℝ ∞ e 0 ∧ ContDiffAt ℝ ∞ e.symm 0 := by
  obtain ⟨s, hz, hs, hfx, hu⟩ := fixed_section A.smooth A.fixed A.vertical_fixed
  let F : Y × V → V := fun z ↦ S (z.2, z.1, s z.1)
  have h0 : F 0 = 0 := by simp [F, hz, show S (0, 0, 0) = 0 from A.zero]
  have hf : ContDiffAt ℝ ∞ F 0 := by
    have ha : ContDiffAt ℝ ∞ S ((0 : V), (0 : Y), s 0) := by rw [hz]; exact A.move
    exact ha.comp (0 : Y × V)
      (contDiffAt_snd.prodMk (contDiffAt_fst.prodMk (hs.comp (f := Prod.fst) (0 : Y × V)
        contDiffAt_fst)))
  have hi (v : V) (h : fderiv ℝ F 0 (0, v) = 0) : v = 0 := by
    have hcomp : F ∘ (fun w : V ↦ ((0 : Y), w)) = fiberOrbit S := by
      ext w
      simp only [F, fiberOrbit, comp_apply, hz, Prod.mk_zero_zero]
    have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp (0 : V)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Y) (0 : V))
    rw [hcomp] at hd
    apply A.free
    rw [map_zero, hd.fderiv]
    exact h
  obtain ⟨e, he, hform, he0, hey, hei⟩ := inverse_over_base hf h0 hi
  exact ⟨s, e, hz, hs, hfx, hu, he, hform, he0, hey, hei⟩

end VerticalReturn

end SmoothDynamics.RankOne
