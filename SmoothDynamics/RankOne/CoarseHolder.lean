/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseDisk
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Hölder control in the original stable coordinates

A smooth retraction is uniformly Lipschitz after shrinking the common
disk. Precomposing with it therefore preserves the exponent. This lets
the induction use the original Hölder bound at each step.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]

/-- Centered, jointly continuous germs satisfying a common two-point
Hölder bound along plaques. -/
structure HolderGerm (v : X → E → F) : Prop where
  zero : ∀ x, v x 0 = 0
  joint : ∀ᶠ z in 𝓝 (0 : E), ∀ x, ContinuousAt (uncurry v) (x, z)
  holder : ∃ R H θ : ℝ, 0 < R ∧ 0 ≤ H ∧ 0 < θ ∧ θ < 1 ∧
    ∀ x, ∀ u ∈ ball (0 : E) R, ∀ w ∈ ball 0 R, ‖v x u - v x w‖ ≤ H * ‖u - w‖ ^ θ

namespace HolderGerm

variable {v : X → E → F}

omit [NormedSpace ℝ E] in
theorem small (h : HolderGerm v) {P : F → Prop} (hp : ∀ᶠ w in 𝓝 (0 : F), P w) :
    ∀ᶠ z in 𝓝 (0 : E), ∀ x, P (v x z) := by
  obtain ⟨R, H, θ, hR, _, ht, _, hH⟩ := h.holder
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hp
  have hc : ContinuousAt (fun z : E ↦ H * ‖z‖ ^ θ) 0 :=
    continuousAt_const.mul (continuousAt_id.norm.rpow_const (Or.inr ht.le))
  have hb := hc.eventually_lt (continuousAt_const (y := s)) (by simpa [Real.zero_rpow ht.ne'])
  filter_upwards [ball_mem_nhds (0 : E) hR, hb] with z hz hz'
  intro x
  apply hsub
  rw [mem_ball, dist_zero_right]
  have hh := hH x z hz 0 (mem_ball_self hR)
  rw [h.zero, sub_zero, sub_zero] at hh
  exact hh.trans_lt hz'

theorem comp {f : X → E → E} (h : HolderGerm v) (hf : Germ f) :
    HolderGerm (fun x ↦ v x ∘ f x) := by
  refine ⟨fun x ↦ by simp [hf.zero, h.zero], ?_, ?_⟩
  · obtain ⟨_, hd⟩ := hf.regular
    filter_upwards [hd, hf.small h.joint] with z hz hv
    intro x
    exact (hv x x).comp (g := uncurry v) (f := fun p : X × E ↦ (p.1, f p.1 p.2))
      (continuousAt_fst.prodMk (hz x).1)
  obtain ⟨R, H, θ, hR, hH, ht, ht', h⟩ := h.holder
  obtain ⟨s, L, hs, hL, hl⟩ := hf.lipschitz
  have hr : ∀ᶠ z in 𝓝 (0 : E), z ∈ ball 0 R := ball_mem_nhds _ hR
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hf.small hr)
  refine ⟨min s r, H * L ^ θ, θ, lt_min hs hr, by positivity, ht, ht', ?_⟩
  intro x u hu w hw
  have hm (z) (hz : z ∈ ball (0 : E) (min s r)) := hsub (ball_subset_ball (min_le_right s r) hz)
  have hib := ball_subset_ball (x := (0 : E)) (min_le_left s r)
  apply (h x _ (hm u hu x) _ (hm w hw x)).trans
  rw [mul_assoc, ← Real.mul_rpow hL.le (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (hl x _ (hib hu) _ (hib hw)) ht.le) hH

end HolderGerm


end SmoothDynamics.RankOne.Coarse
