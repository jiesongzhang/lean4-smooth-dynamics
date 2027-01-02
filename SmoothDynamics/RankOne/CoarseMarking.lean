/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseHolder
import Mathlib.Tactic.Positivity

/-!
# A bi-Hölder model marking in the full plaque coordinates

The image of a uniformly bounded disk under centered Hölder maps is
uniformly bounded. Thus the logarithmic coordinate changes and model
linear projections can be composed before choosing any smooth slice.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G]

/-- A common two-point bound at each fixed, finite model radius. -/
def BoundedHolder (f : X → E → F) (θ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ L : ℝ, 0 < L ∧ ∀ x, ∀ u : E, ‖u‖ ≤ r → ∀ w : E, ‖w‖ ≤ r →
    ‖f x u - f x w‖ ≤ L * ‖u - w‖ ^ θ

variable {f : X → E → F} {g : X → F → G} {θ α : ℝ}

theorem BoundedHolder.comp (hg : BoundedHolder g α) (hf : BoundedHolder f θ)
    (h₀ : ∀ x, f x 0 = 0) (ht : 0 ≤ θ) (ha : 0 ≤ α) :
    BoundedHolder (fun x ↦ g x ∘ f x) (θ * α) := by
  intro r hr
  obtain ⟨L, hl, hL⟩ := hf r hr
  obtain ⟨H, hh, hH⟩ := hg (L * r ^ θ) (by positivity)
  have hm (x) (z) (hz : ‖z‖ ≤ r) : ‖f x z‖ ≤ L * r ^ θ := by
    have hb := hL x z hz 0 (by simpa using hr.le)
    rw [h₀, sub_zero, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz ht) hl.le)
  refine ⟨H * L ^ α, by positivity, fun x u hu w hw ↦ ?_⟩
  apply (hH x _ (hm x u hu) _ (hm x w hw)).trans
  rw [Real.rpow_mul (norm_nonneg _) θ α, mul_assoc, ← Real.mul_rpow hl.le (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (hL x u hu w hw) ha) hh.le

theorem BoundedHolder.precomp [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : BoundedHolder g θ) (ht : 0 ≤ θ) (L : E →L[ℝ] F) :
    BoundedHolder (fun x ↦ g x ∘ L) θ := by
  have hL : BoundedHolder (fun _ : X ↦ L) 1 := by
    intro r _
    refine ⟨‖L‖ + 1, by positivity, fun _ u _ w _ ↦ ?_⟩
    rw [Real.rpow_one, ← map_sub]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  simpa only [one_mul] using h.comp hL (fun _ ↦ map_zero L) zero_le_one ht

variable [MetricSpace X]

/-- Model logarithm coordinates transported by a marking into the
original smooth full charts. The homeomorphisms are only topological. -/
structure Marking (X E F : Type*) [MetricSpace X] [NormedAddCommGroup E]
    [NormedAddCommGroup F] where
  chart : X → E ≃ₜ F
  zero : ∀ x, chart x 0 = 0
  forward : Continuous (fun p : X × E ↦ chart p.1 p.2)
  backward : Continuous (fun p : X × F ↦ (chart p.1).symm p.2)
  θ : ℝ
  pos : 0 < θ
  small : θ < 1
  holder : BoundedHolder (fun x ↦ chart x) θ
  inverse : BoundedHolder (fun x ↦ (chart x).symm) θ

namespace Marking

variable (H : Marking X E F)

theorem symm_zero (x : X) : (H.chart x).symm 0 = 0 :=
  (H.chart x).injective (by rw [H.zero, Homeomorph.apply_symm_apply])

variable [NormedSpace ℝ E]

/-- A model endomorphism acting separately in each original plaque. -/
def selector (P : E →L[ℝ] E) (x : X) : F → F :=
  H.chart x ∘ P ∘ (H.chart x).symm

theorem select (P : E →L[ℝ] E) (x : X) (z : E) :
    H.selector P x (H.chart x z) = H.chart x (P z) := by
  simp [selector]

theorem selector_zero (P : E →L[ℝ] E) (x : X) : H.selector P x 0 = 0 := by
  simp [selector, H.symm_zero, H.zero]

theorem selector_holder (P : E →L[ℝ] E) : HolderGerm (H.selector P) := by
  have ht := H.pos
  have hc : Continuous (uncurry (H.selector P)) :=
    H.forward.comp (f := fun p : X × F ↦ (p.1, P ((H.chart p.1).symm p.2)))
      (continuous_fst.prodMk (P.continuous.comp H.backward))
  have h : BoundedHolder (H.selector P) (H.θ * H.θ) :=
    (H.holder.precomp ht.le P).comp H.inverse H.symm_zero ht.le ht.le
  obtain ⟨L, hl, hL⟩ := h 1 one_pos
  refine ⟨H.selector_zero P, Eventually.of_forall fun _ _ ↦ hc.continuousAt,
    1, L, H.θ * H.θ, one_pos, hl.le, mul_pos ht ht,
    (mul_lt_of_lt_one_right ht H.small).trans H.small, fun x u hu w hw ↦ ?_⟩
  rw [mem_ball, dist_zero_right] at hu hw
  exact hL x u hu.le w hw.le

/-- The coordinate change covering a model automorphism. -/
def change (σ : X → X) (A : E ≃L[ℝ] E) (x : X) : F ≃ₜ F :=
  ((H.chart x).symm.trans A.toHomeomorph).trans (H.chart (σ x))

theorem change_zero (σ : X → X) (A : E ≃L[ℝ] E) (x : X) : H.change σ A x 0 = 0 := by
  change H.chart (σ x) (A ((H.chart x).symm 0)) = 0
  rw [H.symm_zero, map_zero, H.zero]

theorem change_apply (σ : X → X) (A : E ≃L[ℝ] E) (x : X) (z : E) :
    H.change σ A x (H.chart x z) = H.chart (σ x) (A z) := by
  change H.chart (σ x) (A ((H.chart x).symm (H.chart x z))) = _
  rw [Homeomorph.symm_apply_apply]

theorem joint_change {σ : X → X} (hs : Continuous σ) (A : E ≃L[ℝ] E) :
    Continuous (fun p : X × F ↦ H.change σ A p.1 p.2) :=
  H.forward.comp (f := fun p : X × F ↦ (σ p.1, A ((H.chart p.1).symm p.2)))
    ((hs.comp continuous_fst).prodMk (A.continuous.comp H.backward))

theorem joint_inverse {σ : X → X} (hs : Continuous σ) (A : E ≃L[ℝ] E) :
    Continuous (fun p : X × F ↦ (H.change σ A p.1).symm p.2) :=
  H.forward.comp (f := fun p : X × F ↦ (p.1, A.symm ((H.chart (σ p.1)).symm p.2)))
    (continuous_fst.prodMk (A.symm.continuous.comp (H.backward.comp
      ((hs.comp continuous_fst).prodMk continuous_snd))))

end Marking


end SmoothDynamics.RankOne.Coarse
