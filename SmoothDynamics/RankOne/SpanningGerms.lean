/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SpanningTest
public import SmoothDynamics.RankOne.CurveComparison
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Localizing the comparison curves

The transverse coordinate is smooth near the point on the reference
slice. The comparison curves have centers tending to that point, and
their speeds are uniformly bounded. Restricting centers and times puts
their images in a compact set on which the coordinate is smooth.
-/

@[expose] public section

open Filter Function Manifold Metric Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {ι E P B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Uniform smallness after subtracting the value at zero. -/
theorem UniformlySmooth.small_sub_origin {g : ι → E → P} (hg : UniformlySmooth g) :
    UniformSmall (fun i x ↦ g i x - g i 0) := by
  obtain ⟨r, hr, _, hb⟩ := hg.bounds
  obtain ⟨C, _, hc⟩ := hb 0
  have hz : ∀ i, ‖g i 0‖ ≤ C := fun i ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hc i 0 (mem_ball_self hr)
  have h : UniformlySmooth (fun i (_ : E) ↦ g i 0) := UniformlySmooth.constants hz
  exact (hg.sub h).small fun i ↦ sub_self _

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {x : M} {f : M → B}

/-- Test the two types of short curves using smoothness of the transverse
coordinate only near the reference point. On constant curves the auxiliary
comparison may be chosen constant at that point. -/
theorem SpanningTest.of_comparison_germs [I.Boundaryless] [FiniteDimensional ℝ P]
    (hf : ContinuousAt f x) {U : Set E} (hU : U ∈ 𝓝 (extChartAt I x x))
    {d : ℕ} (G : SpanningCurves U d) {u : P → B} {p : P}
    (hu : ∀ᶠ w in 𝓝 p, ContDiffAt ℝ ∞ u w)
    {g : E → Fin d → ℝ → P} (hg : UniformlySmooth fun a : U × Fin d ↦ g a.1 a.2)
    (hp : ∀ i, Tendsto (fun z ↦ g z i 0) (𝓝 (extChartAt I x x)) (𝓝 p))
    {r : ℝ} (hr : 0 < r)
    (he : ∀ z ∈ U, ∀ i : Fin d,
      (∀ t ∈ ball (0 : ℝ) r, f ((extChartAt I x).symm (G.arc z i t)) =
        f ((extChartAt I x).symm z)) ∨
      (∀ t ∈ ball (0 : ℝ) r, f ((extChartAt I x).symm (G.arc z i t)) = u (g z i t))) :
    SpanningTest I f x := by
  let e := extChartAt I x
  obtain ⟨ε, hε, hK⟩ := nhds_basis_closedBall.mem_iff.mp hu
  have hp' : ∀ᶠ z in 𝓝 (e x), ∀ i, dist (g z i 0) p < ε / 2 :=
    eventually_all.mpr fun i ↦ (hp i).eventually (ball_mem_nhds p (half_pos hε))
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [e] using ((continuousOn_extChartAt_symm (I := I) x).continuousAt
      (extChartAt_target_mem_nhds x)).tendsto
  have hb : ∀ᶠ z in 𝓝 (e x), ‖f (e.symm z)‖ < ‖f x‖ + 1 :=
    (hf.tendsto.comp ht).norm.eventually (gt_mem_nhds (lt_add_one _))
  let V := {z : E | z ∈ U ∧ (∀ i, dist (g z i 0) p < ε / 2) ∧ ‖f (e.symm z)‖ < ‖f x‖ + 1}
  have hv : V ∈ 𝓝 (e x) := inter_mem hU (hp'.and hb)
  have hsub : V ⊆ U := fun _ hz ↦ hz.1
  obtain ⟨s, hs, hmove⟩ := hg.small_sub_origin _ (half_pos hε)
  refine ⟨V, hv, d, G.restrict hsub, ?_⟩
  apply (G.restrict hsub).along_of_comparisons (f := f ∘ e.symm) (C := ‖f x‖ + 1)
    (fun _ hz ↦ hz.2.2.le)
    (isCompact_closedBall p ε) (u := u) (fun _ hw ↦ hK hw)
    (hg.reindex (fun a : V × Fin d ↦ (⟨a.1, hsub a.1.property⟩, a.2))) (lt_min hr hs)
  intro a
  rcases he a.1 (hsub a.1.property) a.2 with h | h
  · exact Or.inl fun t ht ↦ h t (ball_subset_ball (min_le_left _ _) ht)
  right
  intro t ht
  refine ⟨?_, h t (ball_subset_ball (min_le_left _ _) ht)⟩
  have hm := hmove (⟨a.1, hsub a.1.property⟩, a.2) t (ball_subset_ball (min_le_right _ _) ht)
  dsimp only at hm
  rw [mem_ball, dist_zero_right, ← dist_eq_norm] at hm
  exact ball_subset_closedBall (mem_ball.mpr
    (lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hm (a.1.property.2.1 a.2)).trans_eq
      (add_halves ε))))

end SmoothDynamics.RankOne
