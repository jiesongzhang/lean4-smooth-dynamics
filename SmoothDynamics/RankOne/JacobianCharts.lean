/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JacobianProduct
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Smooth inverse for a marked homeomorphism

The chart Jacobian is nonsingular somewhere in every open set, since
the image of a critical open set would have Haar measure zero. The
local product estimate then rules out any critical point. A final
application of the inverse function theorem yields a smooth inverse.

The hyperbolic local product bounds, periodic density, and the
Jacobian equation in the chosen densities are inputs.
-/

@[expose] public section

open Function Filter Set Topology MeasureTheory Manifold
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth homeomorphism in charts has a regular point in every
neighborhood of a point of its source. -/
theorem exists_regular_near (e : OpenPartialHomeomorph E E) {a : E} (ha : a ∈ e.source)
    (h : ContDiffAt ℝ ∞ e a) {U : Set E} (hu : U ∈ 𝓝 a) :
    ∃ y ∈ U, (fderiv ℝ e y).det ≠ 0 := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hd : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ e y :=
    ((h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h' ↦ h'.differentiableAt one_ne_zero
  let V := U ∩ {y | DifferentiableAt ℝ e y}
  have hv : V ∈ 𝓝 a := inter_mem hu hd
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp (e.image_mem_nhds ha hv)
  have hm := ho.measure_pos μ ⟨_, hw⟩
  by_contra! hn
  have he : μ (e '' V) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ e) μ
      (fun y hy ↦ (show DifferentiableAt ℝ e y from hy.2).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy ↦ hn y hy.1)
  exact (hm.trans_le (measure_mono hW)).ne' he

/-- A nonsingular point in a chart gives a smooth inverse germ. -/
theorem inverse_at_regular (e : OpenPartialHomeomorph E E) {a : E} (ha : a ∈ e.source)
    (h : ContDiffAt ℝ ∞ e a) (hd : (fderiv ℝ e a).det ≠ 0) :
    ContDiffAt ℝ ∞ e.symm (e a) := by
  let := FiniteDimensional.completeSpace ℝ E
  let L := fderiv ℝ e a
  have hk : LinearMap.ker L.toLinearMap = ⊥ :=
    not_ne_iff.mp fun hne ↦ hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
  have hi := LinearMap.ker_eq_bot.mp hk
  have hs := LinearMap.injective_iff_surjective.mp hi
  let A := ContinuousLinearEquiv.ofBijective L hk (LinearMap.range_eq_top.mpr hs)
  apply e.contDiffAt_symm (f₀' := A) (e.map_source ha)
  · rw [e.left_inv ha]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  · rwa [e.left_inv ha]


variable {M N : Type*} [MetricSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace E N] {ψ : M ≃ₜ N}

omit [FiniteDimensional ℝ E] in
/-- The homeomorphism in fixed source and target charts. -/
noncomputable def localRepresentative (E : Type*) [TopologicalSpace E]
    [ChartedSpace E M] [ChartedSpace E N] (ψ : M ≃ₜ N) (x : M) :
    OpenPartialHomeomorph E E :=
  ((chartAt E x).symm.trans ψ.toOpenPartialHomeomorph).trans (chartAt E (ψ x))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem localRepresentative_source (ψ : M ≃ₜ N) (x : M) :
    chartAt E x x ∈ (localRepresentative E ψ x).source := by
  refine ⟨⟨mem_chart_target E x, mem_univ _⟩, ?_⟩
  change ψ ((chartAt E x).symm (chartAt E x x)) ∈ (chartAt E (ψ x)).source
  rw [(chartAt E x).left_inv (mem_chart_source E x)]
  exact mem_chart_source E _

omit [FiniteDimensional ℝ E] in
theorem localRepresentative_smooth (h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ) (x : M) :
    ContDiffAt ℝ ∞ (localRepresentative E ψ x) (chartAt E x x) := by
  have hs := (contMDiffAt_iff.mp (h x)).2
  rw [show range 𝓘(ℝ, E) = univ from range_id, contDiffWithinAt_univ] at hs
  exact hs

/-- The zero set of the Jacobian is independent of the choice of
smooth positive densities. Only its description in charts is needed. -/
def RepresentsJacobian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [ChartedSpace E N] (ψ : M ≃ₜ N) (J : M → ℝ) : Prop :=
  ∀ x : M, ∀ᶠ y in 𝓝 x, 0 < J y ↔
    (fderiv ℝ (localRepresentative E ψ x) (chartAt E x y)).det ≠ 0

/-- Density needs no separate Sard hypothesis in the equidimensional case. -/
theorem RepresentsJacobian.dense {J : M → ℝ} (hj : RepresentsJacobian E ψ J)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ) : Dense {y | 0 < J y} := by
  intro x
  refine mem_closure_iff_nhds.mpr fun U hu ↦ ?_
  have ht := (chartAt E x).image_mem_nhds (mem_chart_source E x) (inter_mem hu (hj x))
  obtain ⟨y, ⟨z, ⟨hz, he⟩, rfl⟩, hy⟩ :=
    exists_regular_near _ (localRepresentative_source ψ x) (localRepresentative_smooth hs x) ht
  exact ⟨z, hz, he.mpr hy⟩


/-- The inverse function theorem transfers regularity to the inverse
at the image of any regular point. -/
theorem RepresentsJacobian.inverse_at {J : M → ℝ} (hj : RepresentsJacobian E ψ J)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ) {x : M} (hx : 0 < J x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm (ψ x) := by
  have hi := inverse_at_regular _ (localRepresentative_source ψ x)
    (localRepresentative_smooth hs x) ((hj x).self_of_nhds.mp hx)
  have he : localRepresentative E ψ x (chartAt E x x) = chartAt E (ψ x) (ψ x) := by
    change chartAt E (ψ x) (ψ ((chartAt E x).symm (chartAt E x x))) = _
    rw [(chartAt E x).left_inv (mem_chart_source E x)]
  rw [he] at hi
  refine contMDiffAt_iff.mpr ⟨ψ.symm.continuous.continuousAt, ?_⟩
  rw [ψ.symm_apply_apply]
  exact hi.contDiffWithinAt

/-- Smoothness of the inverse follows from the Jacobian equation,
periodic density and uniform local product bounds. -/
theorem smooth_inverse_of_jacobian [PreconnectedSpace M] {J d : M → ℝ}
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ)
    (hj : RepresentsJacobian E ψ J) (hc : Continuous J) (hn : ∀ x, 0 ≤ J x)
    {g : Equiv.Perm M} {δ D q : ℝ} (hg : LocalProductBounds g δ D q)
    (hp : Dense {x | ∃ m : ℕ, 0 < m ∧ IsPeriodicPt g m x})
    (he : ∀ x, J x = J (g x) * Real.exp (d x))
    {L : ℝ} (hl : 0 ≤ L) (hd : ∀ x y, |d x - d y| ≤ L * dist x y) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm := by
  intro y
  obtain ⟨x, rfl⟩ := ψ.surjective y
  exact hj.inverse_at hs (hg.positive hc hn he hl hd hp (hj.dense hs) x)

end SmoothDynamics.RankOne
