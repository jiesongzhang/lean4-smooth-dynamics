/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.MarkedRegularity

/-!
# Building the wall relation in manifold charts

The base coordinates are recentered at the images of the moving origins.
The chart identities required by the wall relation follow from the
marking equations on the manifolds, before any derivatives of the
comparison maps are known.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Manifold

namespace SmoothDynamics.RankOne

variable {ι D : Type*} [Group D] {d : ℕ} {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace (WallSpace d) Z]

/-- Centered quotient coordinates in the chart at a fixed reference point. -/
noncomputable def chartIncrements (a : Z) (u : ι → D → Z) (i : ι) (t : D) : WallSpace d :=
  extChartAt 𝓘(ℝ, WallSpace d) a (u i t) - extChartAt 𝓘(ℝ, WallSpace d) a (u i 1)

variable {κ : Type*} {n m : κ → ℕ} {X X' : κ → Type*}
  [∀ k, TopologicalSpace (X k)] [∀ k, TopologicalSpace (X' k)]
  [∀ k, ChartedSpace (WallSpace (n k)) (X k)]
  [∀ k, ChartedSpace (WallSpace (n k)) (X' k)]
  {g : ∀ k, X k → X' k} {B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)}
  {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {C : Type*} [Group C] [TopologicalSpace C] [ContinuousMul C]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {U : Set E} [CompactSpace U] {p : E → W → E} {q : U → W → F}

/-- The marked comparison in the ambient charts and the given comparisons
on the bases supply a relative wall. The group parameter in the two
parametrizations is the same. -/
theorem WallRelation.in_comparison_charts (k : κ)
    {P P' : NeutralMarking U C W} {R : NeutralModel C D (WallSpace (m k))}
    {σ σ' : U → U} (hB : R.linear = B k)
    (x : M) (z : N) (a : X k) (b : X' k)
    (h : M → N) (r : U → C → M) (u : U → D → X k)
    (A : MarkedPlaqueRegularity P R (chartIncrements (d := n k) a u) σ)
    (A' : MarkedPlaqueRegularity P' R
      (chartIncrements (d := n k) b (fun i ↦ g k ∘ u i)) σ')
    (hr : ∀ i, ContinuousAt (uncurry r) (i, 1))
    (hx : ∀ i, r i 1 ∈ (extChartAt I x).source)
    (hu : ∀ i, ContinuousAt (fun t : U × C ↦ u t.1 (R.quotient t.2)) (i, 1))
    (ha : ∀ i, u i 1 ∈ (extChartAt 𝓘(ℝ, WallSpace (n k)) a).source)
    (hb : ∀ i, g k (u i 1) ∈ (extChartAt 𝓘(ℝ, WallSpace (n k)) b).source)
    (hp : ∀ i, ∀ᶠ t : U × C in 𝓝 (i, 1),
      p t.1 (P.mark t.1 t.2) = extChartAt I x (r t.1 t.2))
    (hq : UniformlySmooth q)
    (hq' : ∀ i, ∀ᶠ t : U × C in 𝓝 (i, 1),
      q t.1 (P'.mark t.1 t.2) = extChartAt J z (h (r t.1 t.2))) :
    WallRelation (n := n) g B (inComparisonCharts I J h x z) p U := by
  let c := fun i ↦ extChartAt 𝓘(ℝ, WallSpace (n k)) a (u i 1)
  refine WallRelation.of_markings k A A' hB hq ?_ a b c ?_ ?_ ?_
  · intro i
    have ho : IsOpen (extChartAt I x).source := by
      rw [extChartAt_source]
      exact (chartAt H x).open_source
    filter_upwards [hp i, hq' i, (hr i).preimage_mem_nhds (ho.mem_nhds (hx i))]
      with t ht ht' he
    rw [ht, ht', inComparisonCharts, comp_apply, comp_apply,
      (extChartAt I x).left_inv (show r t.1 t.2 ∈ _ from he)]
  · have hv : Continuous (fun i ↦ u i 1) := by
      refine continuous_iff_continuousAt.mpr fun i ↦ ?_
      have ht := (hu i).comp (x := i) (f := fun j : U ↦ (j, (1 : C)))
        (continuousAt_id.prodMk continuousAt_const)
      simpa only [comp_def, map_one] using ht
    exact (continuousOn_extChartAt a).comp_continuous hv ha
  · intro i
    refine ⟨(extChartAt _ _).map_source (ha i), ?_⟩
    change g k ((extChartAt 𝓘(ℝ, WallSpace (n k)) a).symm (c i)) ∈
      (extChartAt 𝓘(ℝ, WallSpace (n k)) b).source
    dsimp only [c]
    rw [(extChartAt _ _).left_inv (ha i)]
    exact hb i
  · intro i
    have ho : IsOpen (extChartAt 𝓘(ℝ, WallSpace (n k)) a).source := by
      rw [extChartAt_source]
      exact (chartAt (WallSpace (n k)) a).open_source
    have hmem : u i (R.quotient 1) ∈ (extChartAt 𝓘(ℝ, WallSpace (n k)) a).source := by
      rw [map_one]
      exact ha i
    filter_upwards [(hu i).preimage_mem_nhds (ho.mem_nhds hmem)] with t ht
    have hs : u t.1 (R.quotient t.2) ∈ (extChartAt 𝓘(ℝ, WallSpace (n k)) a).source := ht
    simp only [chartIncrements, comp_apply, c, inComparisonCharts, add_sub_cancel,
      (extChartAt _ _).left_inv hs, (extChartAt _ _).left_inv (ha t.1)]

end SmoothDynamics.RankOne
