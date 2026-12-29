import PesinBridge.Shift
import RenormalisationCLT.Pesin.Charts.AdaptedRepresentatives

/-!
# Affine charts for the original dynamics at a spectral gap

The shift is used to choose the frames. Expressing the diffeomorphism in
these frames recovers the unscaled one-step map at the chart origin.
-/

open Bundle MeasureTheory
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts

noncomputable section
namespace SmoothDynamics.Pesin.GapLinearData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {d du ds : ℕ} {σ a ε : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) σ a ε du ds)

local notation "W" => EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)

/-- Advance on the invariant set carrying the frames. -/
def nextPoint (x : D.data.reg) : D.data.reg :=
  ⟨T x, (D.data.apply_mem_reg_iff x).2 x.property⟩

/-- Identify the fast and slow coordinates with the manifold model space. -/
def coord (x : D.data.reg) : W ≃L[ℝ] E :=
  (D.data.frame x).trans J.symm

def chart (x : D.data.reg) : OpenPartialHomeomorph W M :=
  affineChart I (C.centre (C.pick x)) x (D.coord x)

def rep (x : D.data.reg) : W → W :=
  affineRep (I := I) T (C.centre (C.pick x)) (C.centre (C.pick (T x))) x
    (D.coord x) (D.coord (D.nextPoint x))

omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem chart_zero (x : D.data.reg) : D.chart x 0 = x := by
  unfold chart
  apply affineChart_zero
  exact C.mem_chart_source x

omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem rep_zero (x : D.data.reg) : D.rep x 0 = 0 := by
  unfold rep
  apply affineRep_zero
  exact C.mem_chart_source x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- Commutation with the derivative in the selected ordinary charts. -/
theorem coord_step (x : D.data.reg) (v : W) :
    D.coord (D.nextPoint x) (D.step x v) = C.coordinates.derivative T x (D.coord x v) := by
  have h := congrArg J.symm (D.step_eq x v)
  change J.symm (D.data.frame (D.nextPoint x) (D.step x v)) =
    J.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) (C.coordinates.matrixDerivative J T x)
      (D.data.frame x v)) at h
  rw [BorelTangentCoordinates.toEuclideanCLM_matrixDerivative_apply, J.symm_apply_apply] at h
  exact h

omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem rep_deriv (x : D.data.reg) :
    HasFDerivAt (D.rep x) (D.step x).toContinuousLinearMap 0 := by
  let c := C.centre (C.pick x)
  let c₁ := C.centre (C.pick (T x))
  have hdom : extChartAt I c x ∈ chartDom I T c c₁ := by
    have h₀ : (x : M) ∈ (extChartAt I c).source := C.mem_chart_source x
    refine ⟨(extChartAt I c).map_source h₀, ?_⟩
    simpa only [Set.mem_preimage, (extChartAt I c).left_inv h₀] using
      (show T x ∈ (extChartAt I c₁).source from C.mem_chart_source _)
  have hd : HasFDerivAt (chartRep I T c c₁) (C.coordinates.derivative T x)
      (D.coord x 0 + extChartAt I c x) := by
    rw [map_zero, zero_add, C.derivative_eq_fderiv_chartRep T.contMDiff x]
    exact ((contDiffOn_chartRep T.contMDiff c c₁).differentiableOn one_ne_zero
      |>.differentiableAt ((isOpen_chartDom T.continuous c c₁).mem_nhds hdom)).hasFDerivAt
  have hl : (D.step x).toContinuousLinearMap =
      (D.coord (D.nextPoint x)).symm.toContinuousLinearMap.comp
        ((C.coordinates.derivative T x).comp (D.coord x).toContinuousLinearMap) := by
    refine ContinuousLinearMap.ext fun v => ?_
    exact (D.coord (D.nextPoint x)).eq_symm_apply.mpr (D.coord_step x v)
  rw [hl]
  exact hasFDerivAt_affineRep (Ly := D.coord (D.nextPoint x)) hd

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
theorem coord_bounds (x : D.data.reg) :
    ‖(D.coord x : W →L[ℝ] E)‖ ≤ 2 * ‖(J.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ ∧
      ‖((D.coord x).symm : E →L[ℝ] W)‖ ≤
        D.data.K x * ‖(J : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ := by
  constructor
  · rw [mul_comm]
    exact (J.symm.toContinuousLinearMap.opNorm_comp_le
      (D.data.frame x).toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_left (D.data.norm_frame_le x) (norm_nonneg _))
  · exact ((D.data.frame x).symm.toContinuousLinearMap.opNorm_comp_le
      J.toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_right (D.data.norm_frame_symm_le x) (norm_nonneg _))

end SmoothDynamics.Pesin.GapLinearData
