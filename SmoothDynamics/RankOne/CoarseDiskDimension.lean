/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseExtension
public import SmoothDynamics.RankOne.CoarseOpenDerivative

/-!
# Dimension from a locally open product of plaques

A local retraction of the observation recovers the derivative of the
product in a manifold chart. The observed derivative is injective,
and openness of the product supplies surjectivity in that chart.
-/

@[expose] public section

open Filter Function Set Topology Manifold
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

variable {E W J X H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {e : X → W}

/-- Dimension equality from a first-order observation of a locally
open parametrization at its center. -/
theorem dimension_of_observed_product (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)) {f : J → X} {L : J →L[ℝ] W}
    (hc : ContinuousAt f 0) (hf : HasFDerivAt (e ∘ f) L 0) (hl : Injective L)
    (ho : ∀ s ∈ 𝓝 (0 : J), f '' s ∈ 𝓝 (f 0)) :
    Module.finrank ℝ J = Module.finrank ℝ E := by
  let x := f 0
  let c := extChartAt I x
  let φ := e ∘ c.symm
  have hs : ∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ φ z := smooth_near_chart he x
  obtain ⟨K, hk, hr⟩ := local_retraction hs (injective_in_source_chart he x (hi x))
  have hx : φ (c x) = e x := congrArg e (c.left_inv (mem_extChartAt_source x))
  rw [hx] at hk
  let D := (fderiv ℝ K (e x)).comp L
  have hD : HasFDerivAt (c ∘ f) D 0 := by
    have hK := (hk.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    refine (hK.comp 0 hf).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := I) x),
      hc.eventually ((continuousAt_extChartAt (I := I) x).eventually hr)] with u hu h
    change K (e (c.symm (c (f u)))) = c (f u) at h
    rw [c.left_inv hu] at h
    exact h.symm
  have hφ := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have heq : φ ∘ (c ∘ f) =ᶠ[𝓝 (0 : J)] e ∘ f := by
    filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := I) x)] with u hu
    exact congrArg e (c.left_inv hu)
  have hd : (fderiv ℝ φ (c x)).comp D = L :=
    (hφ.comp 0 hD).unique (hf.congr_of_eventuallyEq heq)
  have hinj : Injective D := by
    intro u v huv
    apply hl
    rw [← hd]
    exact congrArg (fderiv ℝ φ (c x)) huv
  have hsur : Surjective D := by
    apply surjective_of_open_derivative hD hinj
    intro s hs'
    have ht : c.target ∈ 𝓝 (c x) := ((chartAt H x).isOpen_extend_target (I := I)).mem_nhds
      (c.map_source (mem_extChartAt_source x))
    have ht' : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
      have h : ContinuousAt c.symm (c x) :=
        ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt ht).continuousAt
      have h' := h.tendsto
      rwa [c.left_inv (mem_extChartAt_source x)] at h'
    filter_upwards [ht, ht'.eventually (ho s hs')] with y hy h
    obtain ⟨u, hu, hu'⟩ := h
    exact ⟨u, hu, (congrArg c hu').trans (c.right_inv hy)⟩
  exact (LinearEquiv.ofBijective D.toLinearMap ⟨hinj, hsur⟩).finrank_eq

end SmoothDynamics.RankOne.Coarse
