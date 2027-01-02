/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ImmersionBounds
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smooth extensions of observations

A left inverse of the differential of an embedding supplies a square
map in each source chart. Invert it on a neighborhood and glue the
resulting local extensions using convexity of the pointwise constraints.
This supplies the ambient inverse used in the absorption argument.
-/

@[expose] public section

open Filter Function Set Topology Manifold
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]

/-- A left inverse smooth on one neighborhood simultaneously for all orders. -/
private theorem local_retraction {f : E → W} {a : E}
    (hf : ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ f u)
    (hi : Injective (fderiv ℝ f a)) :
    ∃ K : W → E, (∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ K y) ∧
      (∀ᶠ u in 𝓝 a, K (f u) = u) := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨L, hL⟩ := (fderiv ℝ f a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := L.toContinuousLinearMap
  let g := P ∘ f
  have hs : ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ g u :=
    hf.mono fun u hu ↦ P.contDiff.contDiffAt.comp u hu
  have h₀ := hs.self_of_nhds
  have hd : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap a := by
    refine (P.hasFDerivAt.comp a
      (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    ext v
    exact DFunLike.congr_fun hL v
  have hi' : (fderiv ℝ g a).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E, hd.fderiv.symm⟩
  have hreg := (h₀.continuousAt_fderiv (by simp)).tendsto.eventually hi'.eventually_nhds
  let c := h₀.toOpenPartialHomeomorph g hd (by simp)
  have ha : a ∈ c.source := h₀.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hy := c.map_source ha
  have hc : Tendsto c.symm (𝓝 (g a)) (𝓝 a) := by
    have h := (c.continuousAt_symm hy).tendsto
    rwa [c.left_inv ha] at h
  refine ⟨c.symm ∘ P, ?_, ?_⟩
  · have ht : Tendsto P (𝓝 (f a)) (𝓝 (g a)) := P.continuous.tendsto _
    filter_upwards [ht.eventually (c.open_target.eventually_mem hy),
      (hc.comp ht).eventually (hs.and hreg)] with y hyt h
    obtain ⟨hg, A, hA⟩ := h
    have h' : HasFDerivAt c A.toContinuousLinearMap (c.symm (P y)) := by
      rw [hA]
      exact (hg.differentiableAt (by simp)).hasFDerivAt
    exact (c.contDiffAt_symm hyt h' hg).comp y P.contDiff.contDiffAt
  · filter_upwards [c.open_source.mem_nhds ha] with u hu using c.left_inv hu

variable {M H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {e : M → W}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
private theorem smooth_near_chart {f : M → W} (hf : ContMDiff I 𝓘(ℝ, W) ∞ f) (x : M) :
    ∀ᶠ z in 𝓝 (extChartAt I x x), ContDiffAt ℝ ∞ (f ∘ (extChartAt I x).symm) z := by
  have ho := (chartAt H x).isOpen_extend_target (I := I)
  filter_upwards [ho.mem_nhds ((extChartAt I x).map_source (mem_extChartAt_source x))]
    with z hz
  exact contMDiffAt_iff_contDiffAt.mp ((hf _).comp z
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt (ho.mem_nhds hz)))

private theorem local_extension (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (x : M)
    (hi : Injective (mfderiv I 𝓘(ℝ, W) e x))
    {f : M → W} (hf : ContMDiff I 𝓘(ℝ, W) ∞ f) :
    ∃ b : W → W, (∀ᶠ y in 𝓝 (e x), ContDiffAt ℝ ∞ b y) ∧
      ∀ᶠ z in 𝓝 x, b (e z) = f z := by
  let c := extChartAt I x
  obtain ⟨K, hs, hl⟩ := local_retraction (smooth_near_chart he x)
    (injective_in_source_chart he x hi)
  have hx : (e ∘ c.symm) (c x) = e x := congrArg e (c.left_inv (mem_extChartAt_source x))
  have hk : K (e x) = c x := (congrArg K hx).symm.trans hl.self_of_nhds
  change ∀ᶠ y in 𝓝 ((e ∘ c.symm) (c x)), ContDiffAt ℝ ∞ K y at hs
  rw [hx] at hs
  have ht : Tendsto K (𝓝 (e x)) (𝓝 (c x)) := hk ▸ hs.self_of_nhds.continuousAt.tendsto
  refine ⟨(f ∘ c.symm) ∘ K, ?_, ?_⟩
  · filter_upwards [hs, ht.eventually (smooth_near_chart hf x)] with y hy h
    exact h.comp y hy
  · filter_upwards [extChartAt_source_mem_nhds (I := I) x,
      (continuousAt_extChartAt (I := I) x).eventually hl] with z hz h
    change K (e (c.symm (c z))) = c z at h
    rw [c.left_inv hz] at h
    simp only [comp_apply, h, c.left_inv hz]

/-- Smooth extension from a compact embedded manifold to the entire
ambient space. No choice of a tubular neighborhood is required. -/
theorem extend_observation [CompactSpace M] (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hj : Injective e) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    {f : M → W} (hf : ContMDiff I 𝓘(ℝ, W) ∞ f) :
    ∃ b : W → W, ContDiff ℝ ∞ b ∧ ∀ x, b (e x) = f x := by
  let t := fun y : W ↦ {v : W | ∀ x, e x = y → v = f x}
  have ht (y : W) : Convex ℝ (t y) := by
    intro u hu v hv a b _ _ hab x hx
    rw [hu x hx, hv x hx, ← add_smul, hab, one_smul]
  have hloc (y : W) : ∃ U ∈ 𝓝 y, ∃ b : W → W, ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ b U ∧
      ∀ z ∈ U, b z ∈ t z := by
    by_cases h : y ∈ range e
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨b, hb, hl⟩ := local_extension he x (hi x) hf
      obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hl
      have hc := (ho.isClosed_compl.isCompact.image he.continuous).isClosed
      have hy : e x ∈ (e '' Vᶜ)ᶜ := by
        rintro ⟨w, hw, heq⟩
        exact hw ((hj heq).symm ▸ hx)
      refine ⟨{z | ContDiffAt ℝ ∞ b z} ∩ (e '' Vᶜ)ᶜ,
        inter_mem hb (hc.isOpen_compl.mem_nhds hy), b, fun z hz ↦
          (contMDiffAt_iff_contDiffAt.mpr hz.1).contMDiffWithinAt, ?_⟩
      rintro _ hz w rfl
      exact hV (show w ∈ V from Classical.byContradiction fun hw ↦ hz.2 ⟨w, hw, rfl⟩)
    · exact ⟨(range e)ᶜ, (isCompact_range he.continuous).isClosed.isOpen_compl.mem_nhds h,
        fun _ ↦ 0, contMDiffOn_const, fun _ hz x hx ↦ (hz ⟨x, hx⟩).elim⟩
  obtain ⟨b, hb⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, W) (n := ∞) ht hloc
  exact ⟨b, contMDiff_iff_contDiff.mp b.contMDiff, fun x ↦ hb (e x) x rfl⟩

end SmoothDynamics.RankOne.Coarse
