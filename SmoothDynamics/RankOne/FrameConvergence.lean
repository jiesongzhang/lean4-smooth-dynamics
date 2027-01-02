/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.InteriorEstimates
import all SmoothDynamics.RankOne.JointDerivatives

/-!
# Smooth convergence in a common chart

An equibounded system of spanning curves suffices for continuity in
the smooth topology. The parameter space can be a convergent sequence
together with its limit. No continuity of the curves in the parameter
is required.
-/

@[expose] public section

open Metric Set Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι F : Type*} {E : Type} [TopologicalSpace ι] [CompactSpace ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Local smooth convergence in §8. The closed ball is independent of
the derivative order and of the limiting parameter. -/
theorem FrameFamily.smooth_convergence {U : Set E} {d : ℕ} (G : FrameFamily ι U d)
    {f : ι → E → F} (hc : ContinuousOn (uncurry f) (univ ×ˢ U)) (h : G.Along f)
    {a : E} (ha : U ∈ 𝓝 a) :
    ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ U ∧
      ∀ (i : ι) (k : ℕ), TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (f j))
        (iteratedFDeriv ℝ k (f i)) (𝓝 i) (closedBall a r) := by
  have hc₁ (i) : ContinuousOn (f i) U :=
    hc.comp (f := fun x ↦ (i, x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨trivial, hx⟩)
  have hc₂ : ContinuousOn (fun i ↦ f i a) univ :=
    hc.comp (f := fun i ↦ (i, a)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ ↦ ⟨trivial, mem_of_mem_nhds ha⟩)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc₂
  let g := fun j v ↦ f j (a + v)
  have hg : UniformlySmooth g := G.interior hc₁ h ha (fun i ↦ hM i trivial)
  have ht (i) : ∀ᶠ z in 𝓝 (i, (0 : E)), ContinuousAt (uncurry g) z := by
    let σ := fun p : ι × E ↦ (p.1, a + p.2)
    have hσ : Continuous σ := continuous_fst.prodMk (continuous_const.add continuous_snd)
    have hm : univ ×ˢ U ∈ 𝓝 (σ (i, 0)) :=
      prod_mem_nhds Filter.univ_mem (by simpa [σ] using ha)
    filter_upwards [(hσ.tendsto _).eventually (eventually_eventually_nhds.mpr hm)] with z hz
    exact (hc.continuousAt hz).comp (x := z) (f := σ) hσ.continuousAt
  obtain ⟨R, hR, hcont⟩ := UniformNear.of_compact
    (P := fun i x ↦ ∀ k : ℕ, ContinuousAt
      (fun p : ι × E ↦ iteratedFDeriv ℝ k (g p.1) p.2) (i, x))
    (fun i ↦ (hg.continuous_derivatives ht i).mono fun _ hp ↦ hp.2)
  obtain ⟨b, hb, hbU⟩ := Metric.mem_nhds_iff.mp ha
  let r := min R b / 2
  have hr : 0 < r := half_pos (lt_min hR hb)
  have hr' : r < min R b := half_lt_self (lt_min hR hb)
  refine ⟨r, hr, (closedBall_subset_ball (hr'.trans_le (min_le_right _ _))).trans hbU, ?_⟩
  intro i k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hu := close_on_compact (f := fun j ↦ iteratedFDeriv ℝ k (g j))
    (isCompact_closedBall (0 : E) r) i
    (fun x hx ↦ hcont i x (closedBall_subset_ball (hr'.trans_le (min_le_left _ _)) hx) k) hε
  filter_upwards [hu] with j hj x hx
  have hx' : x - a ∈ closedBall (0 : E) r := by
    simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hx
  rw [dist_comm, dist_eq_norm]
  simpa only [g, iteratedFDeriv_comp_add_left, add_sub_cancel] using hj (x - a) hx'

end SmoothDynamics.RankOne
