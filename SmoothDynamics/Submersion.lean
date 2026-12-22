/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The differential of a submersion

Work in mathlib's local normal form. Composing the differential with the
invertible target chart derivative gives a projection after an invertible
change of variables in the source.
-/

@[expose] public section

open Manifold Function Set Filter
open scoped Topology

namespace SmoothDynamics.Frame

variable {𝕜 E F H G M N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {f : M → N}

/-- Surjectivity at a single point, with no compactness or dimensional restrictions. -/
theorem surjective_mfderiv_at {x : M} (h : IsSubmersionAt I J 1 f x) :
    Surjective (mfderiv I J f x) := by
  let L : E →L[𝕜] F := (ContinuousLinearMap.fst 𝕜 F h.complement).comp
    h.equiv.toContinuousLinearMap
  have hL : Surjective L := by
    intro v
    refine ⟨h.equiv.symm (v, 0), ?_⟩
    change (h.equiv (h.equiv.symm (v, 0))).1 = v
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have heq : (h.codChart.extend J) ∘ f =ᶠ[𝓝 x] L ∘ (h.domChart.extend I) := by
    filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with z hz
    have hz' : z ∈ (h.domChart.extend I).source := by simpa using hz
    have hnormal := h.writtenInCharts ((h.domChart.extend I).map_source hz')
    simp only [Function.comp_apply, PartialEquiv.left_inv _ hz'] at hnormal
    exact hnormal
  have ha := h.domChart.mdifferentiableAt_extend h.domChart_mem_maximalAtlas h.mem_domChart_source
  have hb := h.codChart.mdifferentiableAt_extend h.codChart_mem_maximalAtlas h.mem_codChart_source
  have hsrc := isInvertible_mfderiv_extend h.domChart_mem_maximalAtlas h.mem_domChart_source
  have hs : Surjective (mfderiv I 𝓘(𝕜, F) ((h.codChart.extend J) ∘ f) x) := by
    rw [heq.mfderiv_eq, mfderiv_comp x (L.mdifferentiable _) ha,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
    exact (ContinuousLinearEquiv.surjective _).comp
      (((ContinuousLinearEquiv.surjective _).comp
        (hL.comp (ContinuousLinearEquiv.surjective _))).comp hsrc.surjective)
  rw [mfderiv_comp x hb (h.contMDiffAt.mdifferentiableAt one_ne_zero)] at hs
  have ht := (isInvertible_mfderiv_extend h.codChart_mem_maximalAtlas
    h.mem_codChart_source).injective
  intro w
  obtain ⟨v, hv⟩ := hs (mfderiv J 𝓘(𝕜, F) (h.codChart.extend J) (f x) w)
  exact ⟨v, ht hv⟩

theorem surjective_mfderiv (h : IsSubmersion I J 1 f) (x : M) :
    Surjective (mfderiv I J f x) :=
  surjective_mfderiv_at (h.isSubmersionAt x)

end SmoothDynamics.Frame
