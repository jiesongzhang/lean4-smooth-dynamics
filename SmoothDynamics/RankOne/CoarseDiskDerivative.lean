/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseChord
import Mathlib.Tactic.Abel

/-!
# Derivative of the product of opposite plaques at its center

Move first in one plaque and then in a second plaque based at the
resulting point. Only the second plaque derivative must be continuous
in the base variable. A uniform first order estimate on the second
move avoids differentiating the family across the leaves.
-/

@[expose] public section

open Asymptotics Filter Function Metric Set Topology

namespace SmoothDynamics.RankOne.Coarse

variable {X J K W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem disk_remainder {f : X → K → W} (hg : ∀ x, Differentiable ℝ (f x))
    (hd : Continuous (fun a : X × K ↦ fderiv ℝ (f a.1) a.2))
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : X × K in 𝓝 (x, 0),
      ‖f a.1 a.2 - f a.1 0 - fderiv ℝ (f x) 0 a.2‖ ≤ ε * ‖a.2‖ := by
  let D := fderiv ℝ (f x) 0
  have hs : ∀ᶠ a : X × K in 𝓝 (x, 0), ‖fderiv ℝ (f a.1) a.2 - D‖ < ε :=
    (hd.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa only [Pi.sub_apply, D, sub_self, norm_zero] using hε))
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [prod_mem_nhds hU (ball_mem_nhds (0 : K) hr)] with a ha
  let g := fun z ↦ f a.1 z - D z
  have hder (z : K) : HasFDerivAt g (fderiv ℝ (f a.1) z - D) z :=
    (hg a.1 z).hasFDerivAt.sub D.hasFDerivAt
  have hb (z : K) (hz : z ∈ ball (0 : K) r) : ‖fderiv ℝ g z‖ ≤ ε := by
    rw [(hder z).fderiv]
    exact (show ‖fderiv ℝ (f a.1) z - D‖ < ε from h (a := (a.1, z)) ⟨ha.1, hsub hz⟩).le
  have ht := (convex_ball (0 : K) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hder z).differentiableAt) hb (mem_ball_self hr) ha.2
  dsimp only [g] at ht
  rw [sub_sub_sub_comm, ← map_sub, sub_zero] at ht
  exact ht

/-- The derivative at the center of the product map is the sum of the
two observed tangent maps. -/
theorem disk_product_derivative {p : X → J → X} {q : X → K → X} {e : X → W}
    (hp : ∀ x, p x 0 = x) (hq : ∀ x, q x 0 = x) (hc : Continuous (uncurry p))
    (hf : ∀ x, Differentiable ℝ (e ∘ p x)) (hg : ∀ x, Differentiable ℝ (e ∘ q x))
    (hd : Continuous (fun a : X × K ↦ fderiv ℝ (e ∘ q a.1) a.2)) (x : X) :
    HasFDerivAt (fun z : J × K ↦ e (q (p x z.1) z.2))
      ((fderiv ℝ (e ∘ p x) 0).coprod (fderiv ℝ (e ∘ q x) 0)) 0 := by
  let A := fderiv ℝ (e ∘ p x) 0
  let B := fderiv ℝ (e ∘ q x) 0
  have h₁ : Tendsto (Prod.fst : J × K → J) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have h₂ : Tendsto (fun z : J × K ↦ (p x z.1, z.2)) (𝓝 0) (𝓝 (x, 0)) := by
    have hx : Continuous (fun z : J × K ↦ (x, z.1)) :=
      continuous_const.prodMk continuous_fst
    have h : Continuous (fun z : J × K ↦ (p x z.1, z.2)) :=
      (hc.comp hx).prodMk continuous_snd
    have ht := h.tendsto 0
    change Tendsto _ _ (𝓝 (p x 0, (0 : K))) at ht
    rwa [hp] at ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  have h := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
    (hf x 0).hasFDerivAt) (half_pos hε)
  have h' := disk_remainder (f := fun y ↦ e ∘ q y) hg hd x (half_pos hε)
  filter_upwards [h₁.eventually h, h₂.eventually h'] with z hz hw
  change ‖e (p x (0 + z.1)) - e (p x 0) - A z.1‖ ≤ ε / 2 * ‖z.1‖ at hz
  rw [zero_add, hp] at hz
  change ‖e (q (p x z.1) z.2) - e (q (p x z.1) 0) - B z.2‖ ≤ ε / 2 * ‖z.2‖ at hw
  rw [hq] at hw
  change ‖e (q (p x (0 + z).1) (0 + z).2) - e (q (p x 0) 0) -
    (A z.1 + B z.2)‖ ≤ ε * ‖z‖
  rw [zero_add, hp, hq]
  have he : e (q (p x z.1) z.2) - e x - (A z.1 + B z.2) =
      (e (p x z.1) - e x - A z.1) + (e (q (p x z.1) z.2) - e (p x z.1) - B z.2) := by
    abel
  rw [he]
  refine ((norm_add_le _ _).trans (add_le_add hz hw)).trans ?_
  rw [Prod.norm_def z]
  have hn := (half_pos hε).le
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ‖z.1‖ ‖z.2‖) hn)
    (mul_le_mul_of_nonneg_left (le_max_right ‖z.1‖ ‖z.2‖) hn)).trans_eq
      (by rw [← add_mul, add_halves])

end SmoothDynamics.RankOne.Coarse
