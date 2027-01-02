/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.DensePlaques
public import SmoothDynamics.RankOne.CoarseLeaf
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform germs in a stable coordinate space

All radii may be shrunk, but the shrinkage is independent of the
center. The maps used to remove a slope live on the original, full
stable space. Their common source need not be identified with the
varying tangent space of a child plaque.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jointly continuous, smooth in the plaque variable, centered at
zero and bounded in every positive derivative on a common disk. -/
structure Germ (f : X → E → E) : Prop where
  zero : ∀ x, f x 0 = 0
  regular : ∃ A : ℕ → ℝ, ∀ᶠ z in 𝓝 (0 : E), ∀ x,
    ContinuousAt (uncurry f) (x, z) ∧ ContDiffAt ℝ ∞ (f x) z ∧
    ∀ j : ℕ, 0 < j → ‖iteratedFDeriv ℝ j (f x) z‖ ≤ A j

namespace Germ

variable {f g : X → E → E}

theorem leafwise (h : Germ f) : Leafwise f := by
  obtain ⟨A, hd⟩ := h.regular
  exact ⟨h.zero, A, hd.mono fun _ hz x ↦ (hz x).2⟩

theorem joint (h : Germ f) :
    ∀ᶠ z in 𝓝 (0 : E), ∀ x, ContinuousAt (uncurry f) (x, z) := by
  obtain ⟨_, hd⟩ := h.regular
  exact hd.mono fun _ hz x ↦ (hz x).1

theorem of_leafwise (h : Leafwise f)
    (hc : ∀ᶠ z in 𝓝 (0 : E), ∀ x, ContinuousAt (uncurry f) (x, z)) : Germ f := by
  obtain ⟨A, hd⟩ := h.regular
  refine ⟨h.zero, A, ?_⟩
  filter_upwards [hd, hc] with z hz hc'
  exact fun x ↦ ⟨hc' x, hz x⟩

theorem smooth (h : Germ f) (x : X) : ContDiffAt ℝ ∞ (f x) 0 :=
  h.leafwise.smooth x

theorem derivative (h : Germ f) (x : X) :
    HasFDerivAt (f x) (fderiv ℝ (f x) 0) 0 :=
  ((h.smooth x).differentiableAt (by simp)).hasFDerivAt

theorem derivative_bound (h : Germ f) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (f x) z‖ ≤ L :=
  h.leafwise.derivative_bound

theorem lipschitz (h : Germ f) :
    ∃ R L : ℝ, 0 < R ∧ 0 < L ∧ ∀ x, ∀ u ∈ ball (0 : E) R, ∀ v ∈ ball (0 : E) R,
      ‖f x u - f x v‖ ≤ L * ‖u - v‖ :=
  h.leafwise.lipschitz

/-- Pull a common neighborhood condition back through all the germs. -/
theorem small (h : Germ f) {P : E → Prop} (hp : ∀ᶠ v in 𝓝 (0 : E), P v) :
    ∀ᶠ z in 𝓝 (0 : E), ∀ x, P (f x z) :=
  h.leafwise.small hp

theorem comp (hg : Germ g) (hf : Germ f) : Germ (fun x ↦ g x ∘ f x) := by
  refine of_leafwise (hg.leafwise.comp hf.leafwise) ?_
  filter_upwards [hf.joint, hf.small hg.joint] with z hz ha
  intro x
  exact (ha x x).comp (g := uncurry g) (f := fun p : X × E ↦ (p.1, f p.1 p.2))
    (continuousAt_fst.prodMk (hz x))

theorem linear {L : X → E →L[ℝ] E} (hc : Continuous L) {B : ℝ}
    (hb : ∀ x, ‖L x‖ ≤ B) : Germ (fun x ↦ L x) := by
  have ht : Continuous (fun p : X × E ↦ L p.1 p.2) :=
    (hc.comp continuous_fst).clm_apply continuous_snd
  exact of_leafwise (Leafwise.linear hb) (Eventually.of_forall fun _ _ ↦ ht.continuousAt)

theorem identity : Germ (fun _ : X ↦ (id : E → E)) :=
  linear (L := fun _ ↦ ContinuousLinearMap.id ℝ E) continuous_const (fun _ ↦ le_rfl)

theorem dilate (r : ℝ) : Germ (fun _ : X ↦ fun z : E ↦ r • z) :=
  linear (L := fun _ ↦ r • ContinuousLinearMap.id ℝ E) continuous_const (fun _ ↦ le_rfl)

variable [FiniteDimensional ℝ E]

theorem of_dense {d : Set X} {C : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : DensePlaques f d (ball 0 r) C) (hf : ∀ x, f x 0 = 0) : Germ f := by
  let := FiniteDimensional.completeSpace ℝ E
  refine ⟨hf, C, ?_⟩
  filter_upwards [ball_mem_nhds (0 : E) hr] with z hz
  exact fun x ↦ ⟨h.continuousAt x hz, h.smooth_with_bounds x z hz⟩

theorem continuous_linear_part (h : Germ f) : Continuous (fun x ↦ fderiv ℝ (f x) 0) := by
  let := FiniteDimensional.completeSpace ℝ E
  let := FiniteDimensional.proper ℝ E
  obtain ⟨C, hC⟩ := h.regular
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hC
  have hh (z) (hz : z ∈ ball (0 : E) r) := hs hz
  have hd : DensePlaques f univ (ball 0 r) C :=
    DensePlaques.of_continuousAt dense_univ isOpen_ball
      (fun x z hz ↦ (hh z hz x).1) (fun x _ z hz ↦ (hh z hz x).2.1)
      (fun j hj x _ z hz ↦ (hh z hz x).2.2 j hj)
  exact hd.continuous_fderiv (mem_ball_self hr)

end Germ

end SmoothDynamics.RankOne.Coarse
