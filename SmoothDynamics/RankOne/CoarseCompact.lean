/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseGerm
public import SmoothDynamics.RankOne.CompactPlaqueFamily
public import SmoothDynamics.RankOne.UniformInverse

/-!
# A uniform contraction and inverse from compact full charts

The input on inverse maps is only differentiability at the centers.
Continuous plaque derivatives of the forward map, together with strict
contraction at the centers, suffice for a common contraction disk and
uniform smoothness of both directions.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MetricSpace X] in
theorem leafwise_of_uniform {f : X → E → E} (h : UniformlySmooth f) (hz : ∀ x, f x 0 = 0) :
    Leafwise f := by
  obtain ⟨r, hr, hd, hb⟩ := h
  choose A _ hA using hb
  refine ⟨hz, A, ?_⟩
  filter_upwards [ball_mem_nhds (0 : E) hr] with z hz
  exact fun x ↦ ⟨(hd x).contDiffAt (isOpen_ball.mem_nhds hz), fun j _ ↦ hA j x z hz⟩

theorem germ_of_uniform {f : X → E → E} (h : UniformlySmooth f) (hz : ∀ x, f x 0 = 0)
    (hc : Continuous (uncurry f)) : Germ f :=
  Germ.of_leafwise (leafwise_of_uniform h hz) (Eventually.of_forall fun _ _ ↦ hc.continuousAt)

variable [CompactSpace X]

/-- Strict pointwise contraction at the centers can be strengthened
to a common strict bound on a common disk. -/
theorem compact_contraction {c : X → E → E} (x₀ : X)
    (h : ContinuousPlaqueDerivatives c) (hb : ∀ x, ‖fderiv ℝ (c x) 0‖ < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (c x) z‖ ≤ q := by
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn ⟨x₀, mem_univ _⟩
    h.differential.norm.continuousOn
  obtain ⟨q, hq, hq'⟩ := exists_between (hb a)
  have hu : UniformNear (fun x z ↦ ‖fderiv ℝ (c x) z‖ ≤ q) := by
    refine UniformNear.of_compact fun x ↦ ?_
    have hh : ‖fderiv ℝ (c x) 0‖ < q := (ha (mem_univ x)).trans_lt hq
    rw [← norm_iteratedFDeriv_one] at hh
    have h₁ := ((h x).self_of_nhds.2 1).norm
    filter_upwards [h₁.eventually_lt (continuousAt_const (y := q)) hh] with p hp
    rw [← norm_iteratedFDeriv_one]
    exact hp.le
  obtain ⟨r, hr, hR⟩ := hu
  refine ⟨q, (norm_nonneg _).trans_lt hq, hq', ?_⟩
  filter_upwards [ball_mem_nhds (0 : E) hr] with z hz
  exact fun x ↦ hR x z hz

/-- The inverse family has all the uniform derivative bounds near zero
even if the initial bounds are only for the forward changes of chart. -/
theorem compact_inverse [FiniteDimensional ℝ E] {c : X → E ≃ₜ E}
    (h : ContinuousPlaqueDerivatives (fun x ↦ c x)) (hz : ∀ x, c x 0 = 0)
    (hd : ∀ x, DifferentiableAt ℝ (c x).symm 0) :
    UniformlySmooth (fun x ↦ (c x).symm) := by
  let L := fun x ↦ fderiv ℝ (c x) 0
  have hi (x : X) : Injective (L x) := by
    have h₁ : DifferentiableAt ℝ (c x).symm (c x 0) := by rw [hz]; exact hd x
    have h₂ : DifferentiableAt ℝ (c x) 0 :=
      (h x).self_of_nhds.1.differentiableAt (by simp)
    have he : (c x).symm ∘ c x = id := funext (c x).symm_apply_apply
    have hc := fderiv_comp 0 h₁ h₂
    rw [he, fderiv_id, hz] at hc
    have hl : LeftInverse (fderiv ℝ (c x).symm 0) (L x) :=
      fun z ↦ DFunLike.congr_fun hc.symm z
    exact hl.injective
  have hc : Continuous (fun p : X × E ↦ L p.1 p.2) :=
    (h.differential.comp continuous_fst).clm_apply continuous_snd
  obtain ⟨K, hk, hl⟩ := compact_uniform_lower (L := L) hc hi
  obtain ⟨u, hu⟩ := h.smooth.local_inverse hz hk hl
  refine hu.smooth.congr (hu.right.mono ?_)
  intro x z h'
  exact (c x).injective (h'.trans ((c x).apply_symm_apply z).symm)


end SmoothDynamics.RankOne.Coarse
