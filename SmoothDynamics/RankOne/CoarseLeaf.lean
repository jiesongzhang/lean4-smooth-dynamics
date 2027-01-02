/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HigherAbsorption
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-!
# Uniform leafwise germs

These bounds allow different source and target spaces. No regularity
in the center is imposed, so a bounded choice of linear parameters
can be used even if the image bundle has no global frame.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Leafwise smooth germs with positive derivatives uniformly bounded
on a common neighborhood. -/
structure Leafwise (f : X → E → F) : Prop where
  zero : ∀ x, f x 0 = 0
  regular : ∃ A : ℕ → ℝ, ∀ᶠ z in 𝓝 (0 : E), ∀ x, ContDiffAt ℝ ∞ (f x) z ∧
    ∀ j : ℕ, 0 < j → ‖iteratedFDeriv ℝ j (f x) z‖ ≤ A j

namespace Leafwise

variable {f : X → E → F} {g : X → F → G}

theorem smooth (h : Leafwise f) (x : X) : ContDiffAt ℝ ∞ (f x) 0 := by
  obtain ⟨_, hd⟩ := h.regular
  exact (hd.self_of_nhds x).1

theorem derivative (h : Leafwise f) (x : X) :
    HasFDerivAt (f x) (fderiv ℝ (f x) 0) 0 :=
  ((h.smooth x).differentiableAt (by simp)).hasFDerivAt

theorem derivative_bound (h : Leafwise f) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (f x) z‖ ≤ L := by
  obtain ⟨A, hd⟩ := h.regular
  refine ⟨|A 1| + 1, by positivity, ?_⟩
  filter_upwards [hd] with z hz
  intro x
  rw [← norm_iteratedFDeriv_one]
  exact ((hz x).2 1 zero_lt_one).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem lipschitz (h : Leafwise f) :
    ∃ R L : ℝ, 0 < R ∧ 0 < L ∧ ∀ x, ∀ u ∈ ball (0 : E) R, ∀ v ∈ ball (0 : E) R,
      ‖f x u - f x v‖ ≤ L * ‖u - v‖ := by
  obtain ⟨L, hl, hL⟩ := h.derivative_bound
  obtain ⟨_, hd⟩ := h.regular
  obtain ⟨R, hr, hR⟩ := Metric.mem_nhds_iff.mp (hd.and hL)
  refine ⟨R, L, hr, hl, fun x u hu v hv ↦ ?_⟩
  exact (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ ((show _ ∧ _ from hR hz).1 x).1.differentiableAt (by simp))
    (fun z hz ↦ (show _ ∧ _ from hR hz).2 x) hv hu

/-- Pull a common neighborhood condition back through all the germs. -/
theorem small (h : Leafwise f) {P : F → Prop} (hp : ∀ᶠ v in 𝓝 (0 : F), P v) :
    ∀ᶠ z in 𝓝 (0 : E), ∀ x, P (f x z) := by
  obtain ⟨R, L, hr, hl, hL⟩ := h.lipschitz
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [ball_mem_nhds (0 : E) hr, ball_mem_nhds (0 : E) (div_pos hs hl)] with z hz hz'
  intro x
  apply hsub
  rw [mem_ball, dist_zero_right]
  have hh := hL x z hz 0 (mem_ball_self hr)
  rw [h.zero, sub_zero, sub_zero] at hh
  rw [mem_ball, dist_zero_right] at hz'
  exact hh.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hl).mp hz')

theorem comp (hg : Leafwise g) (hf : Leafwise f) : Leafwise (fun x ↦ g x ∘ f x) := by
  obtain ⟨A, ha⟩ := hg.regular
  obtain ⟨B, hb⟩ := hf.regular
  refine ⟨fun x ↦ by simp [hf.zero, hg.zero], compositionEstimate A B, ?_⟩
  filter_upwards [hb, hf.small ha] with z hz ha'
  intro x
  obtain ⟨df, bf⟩ := hz x
  obtain ⟨dg, bg⟩ := ha' x x
  exact ⟨dg.comp z df, fun j hj ↦ composition_estimate hj df dg
    (fun k hk _ ↦ bg k hk) (fun k hk _ ↦ bf k hk)⟩

theorem linear {L : X → E →L[ℝ] F} {B : ℝ}
    (hb : ∀ x, ‖L x‖ ≤ B) : Leafwise (fun x ↦ L x) := by
  refine ⟨fun x ↦ map_zero _, fun _ ↦ |B|, Eventually.of_forall fun z x ↦
    ⟨(L x).contDiff.contDiffAt, ?_⟩⟩
  intro j hj
  cases j with
  | zero => exact (lt_irrefl _ hj).elim
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (L x) = fun _ ↦ L x from
      funext fun _ ↦ (L x).hasFDerivAt.fderiv]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (hb x).trans (le_abs_self _)
    | succ n =>
      rw [iteratedFDeriv_succ_const]
      simp

theorem first_comp {c : X → F → G} {k : X → E → F} {q L : ℝ}
    (hc : Leafwise c) (hk : Leafwise k)
    (hC : ∀ᶠ z in 𝓝 (0 : F), ∀ x, ‖fderiv ℝ (c x) z‖ ≤ q)
    (hK : ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (k x) z‖ ≤ L) :
    ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (c x ∘ k x) z‖ ≤ q * L := by
  obtain ⟨_, hs⟩ := hc.regular
  obtain ⟨_, ht⟩ := hk.regular
  filter_upwards [ht, hK, hk.small hs, hk.small hC] with z hz h₁ hs' h₂
  intro x
  rw [fderiv_comp _ ((hs' x x).1.differentiableAt (by simp))
    ((hz x).1.differentiableAt (by simp))]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (h₂ x x) (h₁ x) (norm_nonneg _) ((norm_nonneg _).trans (h₂ x x)))

end Leafwise


end SmoothDynamics.RankOne.Coarse
