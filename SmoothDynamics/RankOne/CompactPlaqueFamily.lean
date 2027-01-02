/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformNear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Uniform neighborhoods from compactness of the plaque parameters

The index varies in a compact space. Smoothness is required only along
the plaques. Joint continuity of their derivatives gives uniform bounds
on a smaller ball.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E F : Type*} [TopologicalSpace ι] [CompactSpace ι]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A condition holding near each point of the compact zero section holds
on the product with a common ball. -/
theorem UniformNear.of_compact {P : ι → E → Prop}
    (h : ∀ i : ι, ∀ᶠ z : ι × E in 𝓝 (i, 0), P z.1 z.2) : UniformNear P := by
  let U := {z : ι × E | P z.1 z.2}
  have hU : (univ : Set ι) ×ˢ {(0 : E)} ⊆ interior U := by
    rintro ⟨i, x⟩ ⟨_, hx⟩
    change x = 0 at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h i)
  obtain ⟨_, V, _, hV, hu, hv, ht⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hU
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hv (mem_singleton 0)))
  exact ⟨r, hr, fun i x hx ↦ interior_subset (ht (show (i, x) ∈ _ from
    ⟨hu (mem_univ i), hrV hx⟩))⟩

/-- Joint continuity at the zero section suffices for uniform smallness. -/
theorem UniformSmall.of_compact {f : ι → E → F}
    (hc : ∀ i, ContinuousAt (uncurry f) (i, 0)) (hz : ∀ i, f i 0 = 0) :
    UniformSmall f := by
  intro R hR
  refine UniformNear.of_compact fun i ↦ ?_
  exact (hc i).preimage_mem_nhds (isOpen_ball.mem_nhds (by
    rw [uncurry_apply_pair, hz]
    exact mem_ball_self hR))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- The plaque derivatives are jointly continuous in a neighborhood of
each origin. No derivative in the parameter is used. -/
def ContinuousPlaqueDerivatives (f : ι → E → F) : Prop :=
  ∀ i : ι, ∀ᶠ z : ι × E in 𝓝 (i, 0), ContDiffAt ℝ ∞ (f z.1) z.2 ∧
    ∀ k : ℕ, ContinuousAt (fun p : ι × E ↦ iteratedFDeriv ℝ k (f p.1) p.2) z

theorem ContinuousPlaqueDerivatives.smooth [FiniteDimensional ℝ E] {f : ι → E → F}
    (h : ContinuousPlaqueDerivatives f) : UniformlySmooth f := by
  obtain ⟨r, hr, hd⟩ := UniformNear.of_compact (P := fun i x ↦ ContDiffAt ℝ ∞ (f i) x ∧
    ∀ k : ℕ, ContinuousAt (fun p : ι × E ↦ iteratedFDeriv ℝ k (f p.1) p.2) (i, x)) h
  have hi : closedBall (0 : E) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  have hk := (isCompact_univ (X := ι)).prod (isCompact_closedBall (0 : E) (r / 2))
  refine ⟨r / 2, half_pos hr, fun i x hx ↦
    (hd i x (hi (ball_subset_closedBall hx))).1.contDiffWithinAt, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
    (f := fun p : ι × E ↦ iteratedFDeriv ℝ k (f p.1) p.2)
    (fun p hp ↦ ((hd p.1 p.2 (hi hp.2)).2 k).continuousWithinAt)
  exact ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun i x hx ↦
    le_max_of_le_right (hC (i, x) ⟨mem_univ i, ball_subset_closedBall hx⟩)⟩

omit [CompactSpace ι] in
/-- The differential at the origin depends continuously on the plaque. -/
theorem ContinuousPlaqueDerivatives.differential {f : ι → E → F}
    (h : ContinuousPlaqueDerivatives f) : Continuous (fun i ↦ fderiv ℝ (f i) 0) := by
  have hc : Continuous (fun i ↦ iteratedFDeriv ℝ 1 (f i) 0) := by
    refine continuous_iff_continuousAt.mpr fun i ↦ ?_
    exact ((h i).self_of_nhds.2 1).comp
      (f := fun j : ι ↦ (j, (0 : E))) (continuousAt_id.prodMk_nhds continuousAt_const)
  have he : (fun i ↦ fderiv ℝ (f i) 0) =
      (continuousMultilinearCurryFin1 ℝ E F) ∘ (fun i ↦ iteratedFDeriv ℝ 1 (f i) 0) := by
    funext i
    apply (continuousMultilinearCurryFin1 ℝ E F).symm.injective
    rw [comp_apply, LinearIsometryEquiv.symm_apply_apply]
    ext m
    rw [continuousMultilinearCurryFin1_symm_apply, iteratedFDeriv_one_apply]
  rw [he]
  exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp hc

/-- Compactness applied to the reciprocal norm on the unit sphere, an
argument valid also in the zero vector space. -/
theorem compact_uniform_lower [FiniteDimensional ℝ E] {L : ι → E →L[ℝ] F}
    (hc : Continuous (fun p : ι × E ↦ L p.1 p.2))
    (hi : ∀ i, Injective (L i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i v, ‖v‖ ≤ C * ‖L i v‖ := by
  have h (i : ι) (v : E) (hv : v ≠ 0) : 0 < ‖L i v‖ :=
    norm_pos_iff.mpr fun he ↦ hv (hi i (he.trans (map_zero _).symm))
  have hk := (isCompact_univ (X := ι)).prod (isCompact_sphere (0 : E) 1)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
    (f := fun p : ι × E ↦ ‖L p.1 p.2‖⁻¹) (by
      refine hc.norm.continuousOn.inv₀ ?_
      intro p hp
      have hx := hp.2
      rw [mem_sphere, dist_zero_right] at hx
      exact (h _ _ (norm_pos_iff.mp (hx.symm ▸ zero_lt_one))).ne')
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun i v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hu : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hb := hC (i, ‖v‖⁻¹ • v) ⟨mem_univ i, hu⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), map_smul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    mul_inv_rev, inv_inv, mul_comm, ← div_eq_mul_inv] at hb
  exact (div_le_iff₀ (h i v hv)).mp (le_max_of_le_right hb)

end SmoothDynamics.RankOne
