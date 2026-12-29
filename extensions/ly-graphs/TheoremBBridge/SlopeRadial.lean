import TheoremBBridge.SlopeUnitSpeed
import RenormalisationCLT.Manifold.ChartMetric

/-!
# Radial lower bound on a unit-speed arc

In a chart normalized by the tangent map at the origin the speed
is still one. The chart expands distances from the origin by at
most 3/2 in a neighborhood. No uniform C¹ control of the parameters
from one origin to the next is needed.
-/

open Set Filter Metric Manifold Bundle RenormalisationCLT.Manifold
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

private theorem radial_euclidean {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ → V} (hg : DifferentiableAt ℝ g 0) (h : ‖fderiv ℝ g 0 1‖ = 1) :
    ∀ᶠ s in 𝓝 0, 3 / 4 * |s| ≤ dist (g s) (g 0) := by
  rw [fderiv_apply_one_eq_deriv] at h
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hg.hasDerivAt).norm
  rw [h] at ht
  have hs := ht.eventually_const_lt (show (3:ℝ) / 4 < 1 by norm_num)
  rw [eventually_nhdsWithin_iff] at hs
  filter_upwards [hs] with s hs
  by_cases h' : s = 0
  · simp [h']
  specialize hs h'
  rw [norm_smul, zero_add, ← dist_eq_norm, Real.norm_eq_abs, abs_inv] at hs
  exact ((lt_inv_mul_iff₀' (abs_pos.mpr h')).mp hs).le

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace V(d) M] [IsManifold I(d) ∞ M]
    [RiemannianBundle TX(d,M)] [IsRiemannianManifold I(d) M]
    [IsContinuousRiemannianBundle V(d) TX(d,M)]

set_option maxHeartbeats 800000 in
/-- A normalized chart, using the trivialization at the base point
as in the metric derivative argument in RenormalisationCLT. -/
theorem radial_of_velocity {γ : ℝ → M} (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I(d) γ 0)
    (hs : ‖velocity d γ 0‖ = 1) :
    ∀ᶠ s in 𝓝 0, |s| ≤ 2 * dist (γ 0) (γ s) := by
  let y := γ 0
  let e := trivializationAt V(d) (TangentSpace I(d)) y
  let A := e.symmL ℝ y
  let g := A ∘ extChartAt I(d) y
  have hsrc : (chartAt V(d) y).source ∈ 𝓝 y := chart_source_mem_nhds V(d) y
  have hA : ContMDiff I(d) 𝓘(ℝ, TangentSpace I(d) y) 1 A :=
    contMDiff_iff_contDiff.mpr A.contDiff
  have hg : ContMDiffOn I(d) 𝓘(ℝ, TangentSpace I(d) y) 1 g (chartAt V(d) y).source :=
    hA.comp_contMDiffOn contMDiffOn_extChartAt
  have hEq (z : M) (hz : z ∈ (chartAt V(d) y).source) :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g z)).toContinuousLinearMap.comp
        (mfderiv I(d) 𝓘(ℝ, TangentSpace I(d) y) g z) = A.comp (e.continuousLinearMapAt ℝ z) := by
    unfold g
    rw [mfderiv_comp z (hA.mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_extChartAt hz), mfderiv_eq_fderiv, A.fderiv,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hz]
    rfl
  have hg' := (hg.contMDiffAt hsrc).mdifferentiableAt one_ne_zero
  have hD : fderiv ℝ (g ∘ γ) 0 1 = velocity d γ 0 := by
    have h := mfderiv_comp 0 hg' hd
    rw [mfderiv_eq_fderiv] at h
    have he := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) (0:ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, TangentSpace I(d) y) ((g ∘ γ) 0) =>
      NormedSpace.fromTangentSpace (𝕜 := ℝ) ((g ∘ γ) 0)
        (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0:ℝ)).symm 1))) h
    refine he.trans ?_
    have h' := DFunLike.congr_fun (hEq y (mem_chart_source _ _)) (velocity d γ 0)
    exact h'.trans (e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' y) _)
  have hdg := radial_euclidean (mdifferentiableAt_iff_differentiableAt.mp (hg'.comp 0 hd))
    (hD ▸ hs)
  have hnear := eventually_norm_symmL_trivializationAt_self_comp_lt V(d) (TangentSpace I(d)) y
    (show (1:ℝ) < 3 / 2 by norm_num)
  have hN : {z | z ∈ (chartAt V(d) y).source ∧
      ‖A.comp (e.continuousLinearMapAt ℝ z)‖ < 3 / 2} ∈ 𝓝 y := inter_mem hsrc hnear
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hN
  filter_upwards [hdg, hd.continuousAt.eventually (ball_mem_nhds y hr)] with s h₁ h₂
  have hl : dist (g (γ s)) (g y) ≤ 3 / 2 * dist (γ s) y := by
    apply dist_coord_le_of_norm_mfderiv_ball (by norm_num) (mem_ball.mp h₂)
      (hg.mono (fun p hp => (hBall hp).1))
    intro z hz
    rw [hEq z (hBall hz).1]
    exact (hBall hz).2.le
  rw [dist_comm]
  exact le_of_mul_le_mul_left ((h₁.trans hl).trans_eq (by dsimp [y]; ring))
    (show (0:ℝ) < 3 / 4 by norm_num)

end LedrappierYoung.StrongArc
