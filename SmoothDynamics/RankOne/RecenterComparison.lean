/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CompactPlaqueFamily
public import SmoothDynamics.RankOne.UniformComposition
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Recenter a comparison map in fixed charts

A smooth map on the quotient induces uniformly smooth maps in the
translated coordinates of a compact family of base points. Only the
continuity of the centers is needed.
-/

@[expose] public section

open Metric Set Filter Function Topology
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne

variable {ι E F : Type*} [TopologicalSpace ι] [CompactSpace ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Translation to moving centers on a compact parameter space. -/
theorem uniform_translates [FiniteDimensional ℝ E] {c : ι → E} {g : E → F} {U : Set E}
    (hc : Continuous c) (h : ∀ i, c i ∈ U) (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    UniformlySmooth (fun i v ↦ g (c i + v)) := by
  have ht : Continuous (fun z : ι × E ↦ c z.1 + z.2) :=
    (hc.comp continuous_fst).add continuous_snd
  apply ContinuousPlaqueDerivatives.smooth
  intro i
  have h₀ : c i + 0 ∈ U := by simpa using h i
  filter_upwards [ht.continuousAt.preimage_mem_nhds
    (ho.mem_nhds (show c (i, (0 : E)).1 + (i, (0 : E)).2 ∈ U from h₀))] with z hz
  have hd : ContDiffAt ℝ ∞ g (c z.1 + z.2) := hg.contDiffAt (ho.mem_nhds hz)
  refine ⟨hd.comp z.2 (contDiffAt_const.add contDiffAt_id), fun k ↦ ?_⟩
  simp only [iteratedFDeriv_comp_add_left]
  exact (hd.continuousAt_iteratedFDeriv (by simp : (k : ℕ∞ω) ≤ ∞)).comp
    (f := fun p : ι × E ↦ c p.1 + p.2) (x := z) ht.continuousAt

/-- Center both domain and range so that the comparison fixes the origin. -/
theorem uniform_increments [FiniteDimensional ℝ E] {c : ι → E} {g : E → F} {U : Set E}
    (hc : Continuous c) (h : ∀ i, c i ∈ U) (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    UniformlySmooth (fun i v ↦ g (c i + v) - g (c i)) := by
  have he := uniform_translates hc h ho hg
  have h₀ : UniformlySmooth (fun i (_ : E) ↦ g (c i)) := by
    simpa only [Function.comp_def, zero_apply, add_zero] using
      he.comp (UniformlySmooth.linear (0 : E →L[ℝ] E)) (fun _ ↦ rfl)
  exact he.sub h₀

variable {H M H' N : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}

/-- The common domain of a pair of charts and a comparison. -/
noncomputable def comparisonDomain (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
    (g : M → N) (x : M) (y : N) : Set E :=
  (extChartAt I x).target ∩ (g ∘ (extChartAt I x).symm) ⁻¹' (extChartAt J y).source

/-- The expression of the comparison in the given charts. -/
noncomputable def inComparisonCharts (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
    (g : M → N) (x : M) (y : N) : E → F :=
  extChartAt J y ∘ g ∘ (extChartAt I x).symm

theorem comparisonDomain_open [I.Boundaryless] {g : M → N} (hg : Continuous g)
    (x : M) (y : N) : IsOpen (comparisonDomain I J g x y) :=
  (hg.comp_continuousOn (continuousOn_extChartAt_symm x)).isOpen_inter_preimage
    (chartAt H x).isOpen_extend_target (by rw [extChartAt_source]; exact (chartAt H' y).open_source)

theorem comparison_continuous {g : M → N} (hg : Continuous g) (x : M) (y : N) :
    ContinuousOn (inComparisonCharts I J g x y) (comparisonDomain I J g x y) :=
  (continuousOn_extChartAt y).comp
    ((hg.comp_continuousOn (continuousOn_extChartAt_symm x)).mono inter_subset_left)
    (fun _ hx ↦ hx.2)

theorem comparison_smooth [IsManifold I ∞ M] [IsManifold J ∞ N] {g : M → N}
    (hg : ContMDiff I J ∞ g) (x : M) (y : N) :
    ContDiffOn ℝ ∞ (inComparisonCharts I J g x y) (comparisonDomain I J g x y) :=
  contMDiffOn_iff_contDiffOn.mp (contMDiffOn_extChartAt.comp
    ((hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).mono inter_subset_left)
    (fun _ hx ↦ by rw [← extChartAt_source J y]; exact hx.2))

/-- The base comparison in the product formula has uniform estimates
in translated quotient coordinates. -/
theorem uniform_base_comparison [I.Boundaryless] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [IsManifold J ∞ N] {g : M → N} (hg : ContMDiff I J ∞ g)
    (x : M) (y : N) {c : ι → E} (hc : Continuous c)
    (h : ∀ i, c i ∈ comparisonDomain I J g x y) :
    UniformlySmooth (fun i v ↦ inComparisonCharts I J g x y (c i + v) -
      inComparisonCharts I J g x y (c i)) :=
  uniform_increments hc h (comparisonDomain_open hg.continuous x y) (comparison_smooth hg x y)

end SmoothDynamics.RankOne
