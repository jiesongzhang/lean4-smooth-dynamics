import LedrappierYoung.MetricPatches

/-!
# Strict derivatives in selected coordinate frames

This adapts the calculation of LedrappierYoung.chart_matrix to
possibly different source and target dimensions. The two chart indices
are fixed at the source and image of the centre while taking chords.
-/

open MeasureTheory Set Metric Filter Bundle Manifold
open SmoothDynamics.Frame
open scoped Topology NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {n d m : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y]
    [RiemannianBundle TX(n,Y)]
    [MetricSpace X] [MeasurableSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)]

noncomputable section


theorem strict_chart_matrix (a : Choice n Y) (b : Choice d X) {g : Y → X}
    (hg : ContMDiff I(n) I(d) 1 g) (z : Y) :
    HasStrictFDerivAt (𝕜 := ℝ) ((chartAt V(d) (b.pick (g z))) ∘ g ∘
      (chartAt V(n) (a.pick z)).symm) (mat a b g z) (chartAt V(n) (a.pick z) z) := by
  have hi : z ∈ (chartAt V(n) (a.pick z)).source := a.fits _ (a.hit _)
  have hj : g z ∈ (chartAt V(d) (b.pick (g z))).source := b.fits _ (b.hit _)
  have hs : ContMDiffAt I(n) I(n) 1 (chartAt V(n) (a.pick z)).symm
      (chartAt V(n) (a.pick z) z) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt V(n) (a.pick z)).open_target.mem_nhds
      ((chartAt V(n) (a.pick z)).map_source hi))
  have ht : ContMDiffAt I(d) I(d) 1 (chartAt V(d) (b.pick (g z)))
      ((g ∘ (chartAt V(n) (a.pick z)).symm) (chartAt V(n) (a.pick z) z)) := by
    rw [Function.comp_apply, (chartAt V(n) (a.pick z)).left_inv hi]
    exact contMDiffOn_chart.contMDiffAt ((chartAt V(d) (b.pick (g z))).open_source.mem_nhds hj)
  refine (ht.comp _ ((hg _).comp _ hs)).contDiffAt.hasStrictFDerivAt ?_ one_ne_zero
  have h := ((ht.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp _
    (((hg.mdifferentiable one_ne_zero) _).hasMFDerivAt.comp _
      (hs.mdifferentiableAt one_ne_zero).hasMFDerivAt)).hasFDerivAt
  unfold mat Choice.e
  rw [Trivialization.coe_continuousLinearEquivAt_eq',
    Trivialization.symm_continuousLinearEquivAt_eq',
    TangentBundle.continuousLinearMapAt_trivializationAt hj,
    TangentBundle.symmL_trivializationAt hi, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  iterate 2 rw [Function.comp_apply, (chartAt V(n) (a.pick z)).left_inv hi] at h
  exact h

def framePoint (a : Choice n Y) (z x : Y) : TangentSpace I(n) z :=
  (a.e z).symm (chartAt V(n) (a.pick z) x - chartAt V(n) (a.pick z) z)

theorem framePoint_sub (a : Choice n Y) (z x y : Y) :
    framePoint a z x - framePoint a z y =
      (a.e z).symm (chartAt V(n) (a.pick z) x - chartAt V(n) (a.pick z) y) := by
  rw [framePoint,framePoint,← map_sub,sub_sub_sub_cancel_right]

end
end LedrappierYoung
