/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SpanningRegularity
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Testing manifold smoothness in a frame of short curves

The frame and the estimates along curves live in an ambient chart. Shrinking
the set of centers preserves all bounds, including the common parameter
radius. This permits a further restriction to a continuity neighborhood
of the function expressed in that chart.
-/

@[expose] public section

open Filter Function Manifold Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

namespace SpanningCurves

variable {U V : Set E} {d : ℕ} (G : SpanningCurves U d)

/-- Shrink the set of centers without changing the frame or the curves. -/
def restrict (h : V ⊆ U) : SpanningCurves V d where
  frame := G.frame
  arc := G.arc
  η := G.η
  pos := G.pos
  le_one := G.le_one
  K := G.K
  one_le := G.one_le
  bound := fun x hx ↦ G.bound x (h hx)
  inv_bound := fun x hx ↦ G.inv_bound x (h hx)
  holder := fun x hx y hy ↦ G.holder x (h hx) y (h hy)
  center := fun x hx ↦ G.center x (h hx)
  velocity := fun x hx ↦ G.velocity x (h hx)
  regular := G.regular.reindex fun a : V × Fin d ↦ (⟨a.1, h a.1.property⟩, a.2)

variable {G} {f : E → B}

theorem Along.restrict (hf : G.Along f) (h : V ⊆ U) : (G.restrict h).Along f :=
  UniformlySmooth.reindex hf fun a : V × Fin d ↦ (⟨a.1, h a.1.property⟩, a.2)

end SpanningCurves

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M → B} {x : M}

/-- Uniform smoothness on spanning curves in local coordinates around `x`. -/
def SpanningTest (I : ModelWithCorners ℝ E H) (f : M → B) (x : M) : Prop :=
  ∃ U ∈ 𝓝 (extChartAt I x x), ∃ (d : ℕ) (G : SpanningCurves U d),
    G.Along (f ∘ (extChartAt I x).symm)

/-- Ambient smoothness follows locally when the pullback is continuous
and the spanning test holds. -/
theorem SpanningTest.contMDiffAt [I.Boundaryless]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]
    (h : SpanningTest I f x) (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    ContMDiffAt I 𝓘(ℝ, B) ∞ f x := by
  let e := extChartAt I x
  have ho : IsOpen e.target := (chartAt H x).isOpen_extend_target
  have he : ContinuousOn e.symm e.target := continuousOn_extChartAt_symm x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [e] using (he.continuousAt (extChartAt_target_mem_nhds x)).tendsto
  obtain ⟨U, hU, d, G, hg⟩ := h
  obtain ⟨V, hV, hv, hx⟩ :=
    mem_nhds_iff.mp (inter_mem (inter_mem hU (extChartAt_target_mem_nhds (I := I) x))
      (ht.eventually hc))
  have hc' : ContinuousOn (f ∘ e.symm) V := by
    intro z hz
    exact ((hV hz).2.comp (he.continuousAt (ho.mem_nhds (hV hz).1.2))).continuousWithinAt
  have hs : ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) :=
    ((G.restrict (fun _ hz ↦ (hV hz).1.1)).contDiffOn hv hc' (hg.restrict _)).contDiffAt
      (hv.mem_nhds hx)
  apply ((contMDiffAt_iff_contDiffAt.mpr hs).comp x contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  exact congrArg f (e.left_inv hy).symm

end SmoothDynamics.RankOne
