/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ImmersionBounds
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# From tangent expansion to separation of nearby points

If two observations of tangent vectors dominate a reference immersion,
one of the corresponding chords must grow. The strict derivative at a
single point controls both endpoints of a chord. Compactness supplies a
common scale for all pairs on the manifold.
-/

@[expose] public section

open Bundle Function Filter Set Topology Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem chord_errors {f : E → W} {a : E} (hf : ContDiffAt ℝ ∞ f a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : E × E in 𝓝 (a, a),
      dist (f p.1) (f p.2) ≤ ‖fderiv ℝ f a (p.1 - p.2)‖ + δ * ‖p.1 - p.2‖ ∧
      ‖fderiv ℝ f a (p.1 - p.2)‖ ≤ dist (f p.1) (f p.2) + δ * ‖p.1 - p.2‖ := by
  have hs := hf.hasStrictFDerivAt_fderiv (by simp)
  filter_upwards [hs.isLittleO.bound hδ] with p hp
  rw [dist_eq_norm]
  have ht := abs_norm_sub_norm_le (f p.1 - f p.2) (fderiv ℝ f a (p.1 - p.2))
  obtain ⟨hl, hu⟩ := abs_le.mp (ht.trans hp)
  constructor <;> linarith only [hl, hu]

private theorem expanding_chord [FiniteDimensional ℝ E] {f g h : E → W} {a : E}
    (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a) (hh : ContDiffAt ℝ ∞ h a)
    (hi : Injective (fderiv ℝ f a)) (hd : ∀ v : E,
      8 * ‖fderiv ℝ f a v‖ ≤ ‖fderiv ℝ g a v‖ + ‖fderiv ℝ h a v‖) :
    ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U, 2 * dist (f x) (f y) ≤
      max (dist (g x) (g y)) (dist (h x) (h y)) := by
  obtain ⟨K, hk, hl⟩ := lower_constant hi
  let δ := (2 * K)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have H : ∀ᶠ p : E × E in 𝓝 (a, a), 2 * dist (f p.1) (f p.2) ≤
      max (dist (g p.1) (g p.2)) (dist (h p.1) (h p.2)) := by
    filter_upwards [chord_errors hf hδ, chord_errors hg hδ, chord_errors hh hδ]
      with p hp hq hr
    have he : δ * ‖p.1 - p.2‖ ≤ ‖fderiv ℝ f a (p.1 - p.2)‖ / 2 := by
      rw [show δ = (2 * K)⁻¹ from rfl, inv_mul_le_iff₀ (by positivity : 0 < 2 * K)]
      linarith only [hl (p.1 - p.2)]
    linarith only [he, hp.1, hq.2, hr.2, hd (p.1 - p.2),
      norm_nonneg (fderiv ℝ f a (p.1 - p.2)),
      le_max_left (dist (g p.1) (g p.2)) (dist (h p.1) (h p.2)),
      le_max_right (dist (g p.1) (g p.2)) (dist (h p.1) (h p.2))]
  obtain ⟨U, hU, V, hV, hw⟩ := mem_nhds_prod_iff.mp H
  exact ⟨U ∩ V, inter_mem hU hV, fun x hx y hy ↦ hw (a := (x, y)) ⟨hx.1, hy.2⟩⟩


/-- Pointwise differential domination gives a neighborhood in which it
suffices to compare pairs of chords. -/
theorem local_chord_doubling [FiniteDimensional ℝ E] {e f g : M → W}
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hf : ContMDiff I 𝓘(ℝ, W) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, W) ∞ g) (x : M)
    (hi : Injective (mfderiv I 𝓘(ℝ, W) e x))
    (hd : ∀ v : TangentSpace I x, 8 * ‖mfderiv I 𝓘(ℝ, W) e x v‖ ≤
      ‖mfderiv I 𝓘(ℝ, W) f x v‖ + ‖mfderiv I 𝓘(ℝ, W) g x v‖) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, 2 * dist (e y) (e z) ≤
      max (dist (f y) (f z)) (dist (g y) (g z)) := by
  let c := extChartAt I x
  have hchart (a : M → W) (ha : ContMDiff I 𝓘(ℝ, W) ∞ a) (v : E) :
      fderiv ℝ (a ∘ c.symm) (c x) v = mfderiv I 𝓘(ℝ, W) a x v := by
    have h := derivative_in_source_chart ha x (mem_extChartAt_source x) v
    rw [mfderiv_extChartAt_self] at h
    exact h
  obtain ⟨V, hv, h⟩ := expanding_chord (smooth_in_source_chart he x)
    (smooth_in_source_chart hf x) (smooth_in_source_chart hg x)
    (injective_in_source_chart he x hi) (fun v ↦ by
      rw [hchart e he, hchart f hf, hchart g hg]
      exact hd v)
  refine ⟨c.source ∩ c ⁻¹' V, inter_mem (extChartAt_source_mem_nhds (I := I) x)
    (continuousAt_extChartAt (I := I) x hv), fun y hy z hz ↦ ?_⟩
  have h' := h _ hy.2 _ hz.2
  simpa only [comp_apply, show extChartAt I x = c from rfl, c.left_inv hy.1,
    c.left_inv hz.1] using h'

omit [NormedSpace ℝ W] in
/-- A uniform scale for the chord estimate, in any compatible metric. -/
theorem chord_scale {X : Type*} [MetricSpace X] [CompactSpace X] {e f g : X → W}
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, 2 * dist (e y) (e z) ≤
      max (dist (f y) (f z)) (dist (g y) (g z))) :
    ∃ δ > (0 : ℝ), ∀ y z, dist y z < δ → 2 * dist (e y) (e z) ≤
      max (dist (f y) (f z)) (dist (g y) (g z)) := by
  choose V hv H using h
  have hcov : (univ : Set X) ⊆ ⋃ x, interior (V x) :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hv x)⟩
  obtain ⟨δ, hδ, hl⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ ↦ isOpen_interior) hcov
  refine ⟨δ, hδ, fun y z hyz ↦ ?_⟩
  obtain ⟨x, hx⟩ := hl y (mem_univ _)
  exact H x y (interior_subset (hx (Metric.mem_ball_self hδ))) z
    (interior_subset (hx (Metric.mem_ball.mpr (dist_comm y z ▸ hyz))))

end SmoothDynamics.RankOne
