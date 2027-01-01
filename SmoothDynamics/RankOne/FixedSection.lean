/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The section of fixed points

In submersion coordinates the return has the form `(y, v) ↦ (y, T(y, v))`.
Use the inverse function theorem on `(y, v) ↦ (y, v - T(y, v))`.
The inverse on the zero section gives both existence and the local
uniqueness needed to transport this section through a mere homeomorphism.
-/

@[expose] public section

open Function Set Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]

/-- A triangular map with nonsingular vertical derivative is a local
diffeomorphism. No control of its horizontal derivative is required. -/
theorem inverse_over_base {f : Y × V → V} (hf : ContDiffAt ℝ ∞ f 0)
    (hz : f 0 = 0) (hv : ∀ v, fderiv ℝ f 0 (0, v) = 0 → v = 0) :
    ∃ e : OpenPartialHomeomorph (Y × V) (Y × V),
      0 ∈ e.source ∧ (∀ z, e z = (z.1, f z)) ∧ e 0 = 0 ∧
      ContDiffAt ℝ ∞ e 0 ∧ ContDiffAt ℝ ∞ e.symm 0 := by
  let := FiniteDimensional.completeSpace ℝ Y
  let := FiniteDimensional.completeSpace ℝ V
  let F : Y × V → Y × V := fun z ↦ (z.1, f z)
  let L := (ContinuousLinearMap.fst ℝ Y V).prod (fderiv ℝ f 0)
  have hL : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨y, v⟩ he
    change (y, fderiv ℝ f 0 (y, v)) = (0, 0) at he
    obtain ⟨rfl, h⟩ := Prod.ext_iff.mp he
    exact Prod.ext rfl (hv v h)
  have hS : Surjective L := LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.mp hL
  let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL)
    (LinearMap.range_eq_top.mpr hS)
  have hd : HasFDerivAt F (B : Y × V →L[ℝ] Y × V) 0 :=
    hasFDerivAt_fst.prodMk (hf.differentiableAt (by simp)).hasFDerivAt
  have hs : ContDiffAt ℝ ∞ F 0 := contDiffAt_fst.prodMk hf
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hs.toOpenPartialHomeomorph F hd hn
  have h0 : F 0 = 0 := Prod.ext rfl hz
  refine ⟨e, hs.mem_toOpenPartialHomeomorph_source hd hn, fun _ ↦ rfl, h0, hs, ?_⟩
  have hi := hs.to_localInverse hd hn
  rw [h0] at hi
  exact hi


/-- The unique local smooth fixed section of a fiberwise map over the
identity. The uniqueness is a statement on an open neighborhood of the
origin in the whole product. -/
theorem fixed_section {T : Y × V → V} (ht : ContDiffAt ℝ ∞ T 0) (h0 : T 0 = 0)
    (hv : ∀ v, fderiv ℝ T 0 (0, v) = v → v = 0) :
    ∃ s : Y → V, s 0 = 0 ∧ ContDiffAt ℝ ∞ s 0 ∧
      (∀ᶠ y in 𝓝 (0 : Y), T (y, s y) = s y) ∧
      ∀ᶠ z : Y × V in 𝓝 0, T z = z.2 → z.2 = s z.1 := by
  let F : Y × V → V := fun z ↦ z.2 - T z
  have hf : ContDiffAt ℝ ∞ F 0 := contDiffAt_snd.sub ht
  have hz : F 0 = 0 := by simp [F, h0]
  have hh (v) (h : fderiv ℝ F 0 (0, v) = 0) : v = 0 := by
    have hd : HasFDerivAt F (ContinuousLinearMap.snd ℝ Y V - fderiv ℝ T 0) 0 :=
      hasFDerivAt_snd.sub (ht.differentiableAt (by simp)).hasFDerivAt
    rw [hd.fderiv] at h
    exact hv v (sub_eq_zero.mp (show v - fderiv ℝ T 0 (0, v) = 0 from h)).symm
  obtain ⟨e, hs, he, he0, _, hi⟩ := inverse_over_base hf hz hh
  have hleft : e.symm 0 = 0 := (congrArg e.symm he0.symm).trans (e.left_inv hs)
  refine ⟨fun y ↦ (e.symm (y, 0)).2, congrArg Prod.snd hleft,
    (hi.comp (0 : Y) (contDiffAt_id.prodMk contDiffAt_const)).snd, ?_, ?_⟩
  · have ht' : (0 : Y × V) ∈ e.target := he0 ▸ e.map_source hs
    have hc : Tendsto (fun y : Y ↦ (y, (0 : V))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [hc (e.open_target.mem_nhds ht')] with y hy
    have h := e.right_inv hy
    rw [he] at h
    obtain ⟨hx, hw⟩ := Prod.ext_iff.mp h
    change (e.symm (y, 0)).1 = y at hx
    have heq : (e.symm (y, 0)).2 = T (e.symm (y, 0)) := sub_eq_zero.mp hw
    have hh : (y, (e.symm (y, 0)).2) = e.symm (y, 0) := Prod.ext hx.symm rfl
    exact (congrArg T hh).trans heq.symm
  · filter_upwards [e.open_source.mem_nhds hs] with z hsz h
    have h' := e.left_inv hsz
    rw [he, show F z = 0 from sub_eq_zero.mpr h.symm] at h'
    exact congrArg Prod.snd h'.symm

end SmoothDynamics.RankOne
