/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseGerm
public import SmoothDynamics.RankOne.Rescaling
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-!
# Choosing a common disk and changing its scale

Rescale source and target by the same factor when conjugating a
contraction. Its first derivative is unchanged at corresponding points.
The estimates of higher order are allowed to depend on that one scale.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → E → E} {r s a : ℝ}

/-- Bounds in a specified disk. -/
structure OnDisk (f : X → E → E) (r : ℝ) : Prop where
  pos : 0 < r
  zero : ∀ x, f x 0 = 0
  joint : ∀ x, ∀ z ∈ ball 0 r, ContinuousAt (uncurry f) (x, z)
  smooth : ∀ x, ∀ z ∈ ball 0 r, ContDiffAt ℝ ∞ (f x) z
  bounds : ∀ j : ℕ, 0 < j → ∃ K : ℝ, ∀ x, ∀ z ∈ ball 0 r, ‖iteratedFDeriv ℝ j (f x) z‖ ≤ K

theorem Germ.disk (h : Germ f) : ∃ r : ℝ, OnDisk f r := by
  obtain ⟨A, ha⟩ := h.regular
  obtain ⟨r, hr, ht⟩ := Metric.mem_nhds_iff.mp ha
  have hu (z) (hz : z ∈ ball (0 : E) r) := ht hz
  exact ⟨r, hr, h.zero, (fun x z hz ↦ (hu z hz x).1), (fun x z hz ↦ (hu z hz x).2.1),
    fun j hj ↦ ⟨A j, fun x z hz ↦ (hu z hz x).2.2 j hj⟩⟩

/-- A scalar dilation of the source disk. -/
theorem dilate_mem (ha : 0 < a) (hs : a ≤ s) {z : E} (hz : z ∈ ball (0 : E) 1) :
    a • z ∈ ball (0 : E) s := by
  rw [mem_ball, dist_zero_right] at hz
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
  exact (mul_lt_of_lt_one_right ha hz).trans_le hs

/-- A single radius can enforce any finite collection of requirements
expressed as one neighborhood condition. -/
theorem choose_scale {P : E → Prop} (hp : ∀ᶠ v in 𝓝 (0 : E), P v) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ ball (0 : E) 1, P (a • z) := by
  obtain ⟨a, ha, hs⟩ := Metric.mem_nhds_iff.mp hp
  exact ⟨a, ha, fun _ hz ↦ hs (dilate_mem ha le_rfl hz)⟩

namespace OnDisk

theorem restrict (h : OnDisk f r) (hs : 0 < s) (hsr : s ≤ r) : OnDisk f s := by
  refine ⟨hs, h.zero, fun x z hz ↦ h.joint x z (ball_subset_ball hsr hz),
    fun x z hz ↦ h.smooth x z (ball_subset_ball hsr hz), ?_⟩
  intro j hj
  obtain ⟨K, hk⟩ := h.bounds j hj
  exact ⟨K, fun x z hz ↦ hk x z (ball_subset_ball hsr hz)⟩

theorem constants (h : OnDisk f r) :
    ∃ A : ℕ → ℝ, ∀ x, ∀ z ∈ ball 0 r, ∀ j : ℕ, 0 < j → ‖iteratedFDeriv ℝ j (f x) z‖ ≤ A j := by
  choose! A hA using h.bounds
  exact ⟨A, fun x z hz j hj ↦ hA j hj x z hz⟩

theorem germ (h : OnDisk f r) : Germ f := by
  obtain ⟨A, hA⟩ := h.constants
  refine ⟨h.zero, A, ?_⟩
  filter_upwards [ball_mem_nhds (0 : E) h.pos] with z hz
  exact fun x ↦ ⟨h.joint x z hz, h.smooth x z hz, hA x z hz⟩

theorem source (h : OnDisk f r) (ha : 0 < a) (hr : a ≤ r) :
    OnDisk (fun x ↦ fun z ↦ f x (a • z)) 1 := by
  refine ⟨one_pos, fun x ↦ by simp [h.zero], ?_, ?_, ?_⟩
  · intro x z hz
    exact (h.joint x _ (dilate_mem ha hr hz)).comp
      (g := uncurry f) (f := fun p : X × E ↦ (p.1, a • p.2))
      (continuousAt_fst.prodMk (continuousAt_const.smul continuousAt_snd))
  · exact fun x z hz ↦ (h.smooth x _ (dilate_mem ha hr hz)).comp z
      (contDiffAt_const.smul contDiffAt_id)
  · intro j hj
    obtain ⟨K, hk⟩ := h.bounds j hj
    refine ⟨‖a ^ j‖ * K, fun x z hz ↦ ?_⟩
    rw [iteratedFDeriv_dilation, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hk x _ (dilate_mem ha hr hz)) (norm_nonneg _)

theorem target (h : OnDisk f r) (a : ℝ) :
    OnDisk (fun x ↦ fun z ↦ a • f x z) r := by
  refine ⟨h.pos, fun x ↦ by simp [h.zero], ?_, ?_, ?_⟩
  · exact fun x z hz ↦ continuousAt_const.smul (h.joint x z hz)
  · exact fun x z hz ↦ contDiffAt_const.smul (h.smooth x z hz)
  · intro j hj
    obtain ⟨K, hk⟩ := h.bounds j hj
    refine ⟨‖a‖ * K, fun x z hz ↦ ?_⟩
    have hd : ContDiffAt ℝ (j : WithTop ℕ∞) (f x) z := (h.smooth x z hz).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' hd, norm_smul]
    exact mul_le_mul_of_nonneg_left (hk x z hz) (norm_nonneg _)

theorem dense [FiniteDimensional ℝ E] (h : OnDisk f r) :
    ∃ C, DensePlaques f univ (ball 0 r) C := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨A, hA⟩ := h.constants
  exact ⟨A, DensePlaques.of_continuousAt dense_univ isOpen_ball h.joint (fun x _ ↦ h.smooth x)
    (fun j hj x _ z hz ↦ hA x z hz j hj)⟩

end OnDisk

/-- Change of scale on both sides of a return. -/
noncomputable def rescaled (f : X → E → E) (a : ℝ) (x : X) (z : E) : E :=
  a⁻¹ • f x (a • z)

omit [MetricSpace X] in
theorem rescaled_derivative (ha : 0 < a) (f : X → E → E) (x : X) (z : E) :
    fderiv ℝ (rescaled f a x) z = fderiv ℝ (f x) (a • z) := by
  change fderiv ℝ (a⁻¹ • (fun w : E ↦ f x (a • w))) z = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, inv_smul_smul₀ ha.ne']

/-- A uniformly controlled representative of the unscaled germ. -/
theorem Germ.unscale {a : ℝ} (ha : 0 < a)
    (h : Germ (fun x ↦ fun z ↦ f x (a • z))) : Germ f := by
  have h' := h.comp (dilate a⁻¹)
  simpa only [comp_def, smul_inv_smul₀ ha.ne'] using h'

end SmoothDynamics.RankOne.Coarse
