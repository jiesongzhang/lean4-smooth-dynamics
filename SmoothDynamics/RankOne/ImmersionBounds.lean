/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Anosov
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Tangent norms under a smooth immersion

On a compact manifold the norm induced by any Euclidean immersion is
uniformly equivalent to the continuous Riemannian norm. We will need
the constants to be independent of the base point of a long iterate.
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

/-- The derivative in a source chart, applied to a tangent vector. -/
theorem derivative_in_source_chart {e : M → W}
    (h : ContMDiff I 𝓘(ℝ, W) ∞ e) (x : M) {y : M}
    (hy : y ∈ (extChartAt I x).source) (v : TangentSpace I y) :
    fderiv ℝ (e ∘ (extChartAt I x).symm) (extChartAt I x y)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v) =
    mfderiv I 𝓘(ℝ, W) e y v := by
  let c := extChartAt I x
  have hs : c.target ∈ 𝓝 (c y) :=
    ((chartAt H x).isOpen_extend_target (I := I)).mem_nhds (c.map_source hy)
  have ht := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt hs
  have he := (h _).comp (c y) ht
  have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ c y :=
    contMDiffAt_extChartAt' (I := I) (x := x) (by simpa using hy)
  have heq : (e ∘ c.symm) ∘ c =ᶠ[𝓝 y] e := by
    have hm : c.source ∈ 𝓝 y := by
      rw [show c.source = (chartAt H x).source from (chartAt H x).extend_source]
      exact (chartAt H x).open_source.mem_nhds (by simpa using hy)
    filter_upwards [hm] with z hz
    exact congrArg e (c.left_inv hz)
  have hid := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, W))
  rw [mfderiv_comp y (he.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hid
  exact DFunLike.congr_fun hid v

theorem smooth_in_source_chart {e : M → W}
    (h : ContMDiff I 𝓘(ℝ, W) ∞ e) (x : M) :
    ContDiffAt ℝ ∞ (e ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply (h _).comp
  apply (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
  exact ((chartAt H x).isOpen_extend_target (I := I)).mem_nhds
    ((extChartAt I x).map_source (mem_extChartAt_source x))

theorem injective_in_source_chart {e : M → W}
    (h : ContMDiff I 𝓘(ℝ, W) ∞ e) (x : M) (hi : Injective (mfderiv I 𝓘(ℝ, W) e x)) :
    Injective (fderiv ℝ (e ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
  intro v w hv
  have h1 := derivative_in_source_chart h x (mem_extChartAt_source x) v
  have h2 := derivative_in_source_chart h x (mem_extChartAt_source x) w
  rw [mfderiv_extChartAt_self] at h1 h2
  exact hi (h1.symm.trans (hv.trans h2))

/-- An injective linear map has a quantitative lower bound. -/
theorem lower_constant [FiniteDimensional ℝ E] {A : E →L[ℝ] W}
    (hi : Injective A) : ∃ K : ℝ, 0 < K ∧ ∀ v, ‖v‖ ≤ K * ‖A v‖ := by
  obtain ⟨K, hK, h⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hi
  refine ⟨K, hK, fun v ↦ ?_⟩
  simpa using h.le_mul_dist v 0

/-- Uniform upper and lower bounds on derivatives in a neighborhood. -/
theorem derivative_bounds_near [FiniteDimensional ℝ E] {f : E → W} {a : E}
    (hf : ContDiffAt ℝ ∞ f a) (hi : Injective (fderiv ℝ f a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 a, ∀ v : E, ‖fderiv ℝ f y v‖ ≤ C * ‖v‖ ∧
      ‖v‖ ≤ C * ‖fderiv ℝ f y v‖ := by
  obtain ⟨K, hK, h⟩ := lower_constant hi
  have hc := hf.continuousAt_fderiv (by simp)
  have h1 : ∀ᶠ y in 𝓝 a, ‖fderiv ℝ f y‖ < ‖fderiv ℝ f a‖ + 1 :=
    hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  have h2 : ∀ᶠ y in 𝓝 a, K * ‖fderiv ℝ f a - fderiv ℝ f y‖ < 1 / 2 := by
    have ht : ContinuousAt (fun y ↦ K * ‖fderiv ℝ f a - fderiv ℝ f y‖) a :=
      continuousAt_const.mul (continuousAt_const.sub hc).norm
    exact ht.eventually (gt_mem_nhds (by norm_num))
  refine ⟨max (‖fderiv ℝ f a‖ + 1) (2 * K), lt_max_of_lt_right (by positivity), ?_⟩
  filter_upwards [h1, h2] with y hy hz v
  constructor
  · exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hy.le.trans (le_max_left _ _)) (norm_nonneg _))
  · have hb := (fderiv ℝ f a - fderiv ℝ f y).le_opNorm v
    rw [sub_apply] at hb
    have hd := (norm_le_norm_sub_add (fderiv ℝ f a v) (fderiv ℝ f y v)).trans
      (add_le_add hb (le_refl _))
    have hh := (h v).trans (mul_le_mul_of_nonneg_left hd hK.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    linarith only [hh, mul_le_mul_of_nonneg_right hz.le (norm_nonneg v)]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
/-- Two-sided control of the differential in the Riemannian norm. -/
theorem local_immersion_bounds [FiniteDimensional ℝ E] {e : M → W}
    (h : ContMDiff I 𝓘(ℝ, W) ∞ e) (x : M) (hi : Injective (mfderiv I 𝓘(ℝ, W) e x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      ‖mfderiv I 𝓘(ℝ, W) e y v‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * ‖mfderiv I 𝓘(ℝ, W) e y v‖ := by
  obtain ⟨A, hA, ha⟩ := eventually_norm_mfderiv_extChartAt_lt I x
  obtain ⟨B, hB, hb⟩ := eventually_norm_mfderivWithin_symm_extChartAt_comp_lt I x
  obtain ⟨D, hD, hd⟩ := derivative_bounds_near (smooth_in_source_chart h x)
    (injective_in_source_chart h x hi)
  have hc := (continuousAt_extChartAt (I := I) x).eventually hd
  refine ⟨max (D * A) (B * D), lt_max_of_lt_left (mul_pos hD hA), ?_⟩
  filter_upwards [ha, hb, hc, chart_source_mem_nhds H x] with y h₁ h₂ h₃ hy v
  have hym : y ∈ (extChartAt I x).source := by simpa using hy
  let c := extChartAt I x
  let L := mfderiv I 𝓘(ℝ, E) c y
  let R := mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (c y)
  obtain ⟨hu, hl⟩ := h₃ (L v)
  rw [derivative_in_source_chart h x hym] at hu hl
  constructor
  · have hL : ‖L v‖ ≤ A * ‖v‖ := (L.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h₁.le (norm_nonneg _))
    apply (hu.trans (mul_le_mul_of_nonneg_left hL hD.le)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hv : R (L v) = v :=
      DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hym) v
    have hR : ‖R (L v)‖ ≤ B * ‖L v‖ := (R.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h₂.le (norm_nonneg _))
    rw [hv, c.left_inv hym] at hR
    apply (hR.trans (mul_le_mul_of_nonneg_left hl hB.le)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- One constant works for all points of a compact manifold. -/
theorem compact_immersion_bounds [FiniteDimensional ℝ E] [CompactSpace M] {e : M → W}
    (h : ContMDiff I 𝓘(ℝ, W) ∞ e) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, ∀ v : TangentSpace I y,
      ‖mfderiv I 𝓘(ℝ, W) e y v‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * ‖mfderiv I 𝓘(ℝ, W) e y v‖ := by
  let P (C : ℝ) (y : M) := ∀ v : TangentSpace I y,
    ‖mfderiv I 𝓘(ℝ, W) e y v‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * ‖mfderiv I 𝓘(ℝ, W) e y v‖
  have mon {C D : ℝ} (hCD : C ≤ D) {x : M} (hC : P C x) : P D x :=
    fun v ↦ ⟨(hC v).1.trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg _)),
      (hC v).2.trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg _))⟩
  have hh : ∃ C : ℝ, 0 < C ∧ ∀ y ∈ (Set.univ : Set M), P C y := by
    apply isCompact_univ.induction_on (p := fun s ↦ ∃ C : ℝ, 0 < C ∧ ∀ y ∈ s, P C y)
    · exact ⟨1, one_pos, by simp⟩
    · rintro s t hst ⟨C, hc, hC⟩
      exact ⟨C, hc, fun x hx ↦ hC x (hst hx)⟩
    · rintro s t ⟨C, hc, hC⟩ ⟨D, _, hD⟩
      refine ⟨max C D, lt_max_of_lt_left hc, fun x hx ↦ ?_⟩
      rcases hx with hs | ht
      · exact mon (le_max_left _ _) (hC x hs)
      · exact mon (le_max_right _ _) (hD x ht)
    · intro x _
      obtain ⟨C, hc, hC⟩ := local_immersion_bounds h x (hi x)
      exact ⟨{y | P C y}, nhdsWithin_le_nhds hC, C, hc, fun _ hy ↦ hy⟩
  exact ⟨hh.choose, hh.choose_spec.1, fun y ↦ hh.choose_spec.2 y (mem_univ _)⟩

end SmoothDynamics.RankOne
