import PesinBridge.Immersion
import PesinBridge.Discs
import PesinBridge.Affine

/-!
# The center tangent of the assembled fast leaf

The zero-time graph already represents the assembled parametrization on
a neighbourhood of zero. Its horizontal differential therefore gives
the entire center tangent in the chosen ordinary chart.
-/

open Filter Topology Manifold Bundle
open scoped ContDiff Manifold
open RenormalisationCLT.PesinCore RenormalisationCLT.PesinCore.DominatedSystem
open RenormalisationCLT.PesinUnstable

namespace SmoothDynamics.Pesin

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [FiniteDimensional ℝ U]
  {sys : DominatedSystem U S} {r₀ r : sys.Rate}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : M ≃ M} {Φ : ℤ → U × S → M} {ρ : ℕ → ℝ} {τ : ℝ}

set_option maxHeartbeats 800000 in
/-- In the tangent trivialization at the chart center, the leaf differential
at zero is the restriction of the frame to its fast summand. -/
theorem FastCharts.center_tangent (C : FastCharts r₀ r T Φ ρ τ)
    (hc : ∀ n, ContDiff ℝ 1 (sys.h n)) (hθ : sys.theta < 1)
    (hz : ∀ n, fderiv ℝ (sys.h n) 0 = 0)
    {c x : M} {J : (U × S) ≃L[ℝ] E}
    (hΦ : Φ 0 = Charts.affineChart I c x J) (hx : x ∈ (extChartAt I c).source) (u : U) :
    let P := leafParamOnRadii r T Φ ρ
    (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ (P 0)
      (mfderiv 𝓘(ℝ, U) I P 0 u) = J (u, 0) := by
  let P := leafParamOnRadii r T Φ ρ
  have hloc : P =ᶠ[𝓝 0] Charts.affineChart I c x J ∘ gpt r 0 := by
    refine (leafParamOnRadii_eventuallyEq_term C.slow C.realizes C.tempered.le
      (k := 0) (u := (0 : U)) (by simpa using C.radius)).trans ?_
    exact Filter.Eventually.of_forall fun v => by simp [term, hΦ]
  have hbase : P 0 = x := by
    rw [hloc.eq_of_nhds, Function.comp_apply, gpt_zero, Charts.affineChart_zero I J hx]
  have hsrc : P 0 ∈ (chartAt H c).source := by
    rw [hbase, ← extChartAt_source I c]
    exact hx
  have hg := ((contDiff_graphMap r hc hθ 0).differentiable one_ne_zero 0).hasFDerivAt
  rw [tangent_at_center r hθ hc hz 0] at hg
  have hgr : HasFDerivAt (gpt r 0) ((ContinuousLinearMap.id ℝ U).prod (0 : U →L[ℝ] S)) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : U)).prodMk hg
  have hdom : gpt r 0 0 ∈ (Charts.affineChart I c x J).source := by
    rw [Charts.mem_affineChart_source, gpt_zero, map_zero, zero_add]
    exact (extChartAt I c).map_source hx
  have hP : MDifferentiableAt 𝓘(ℝ, U) I P 0 :=
    (((Charts.contMDiffAt_affineChart hdom).mdifferentiableAt (by simp)).comp 0
      (mdifferentiableAt_iff_differentiableAt.mpr hgr.differentiableAt)).congr_of_eventuallyEq hloc
  have hcoord : extChartAt I c ∘ P =ᶠ[𝓝 0] fun v => J (gpt r 0 v) + extChartAt I c x := by
    filter_upwards [hloc, hgr.continuousAt.eventually
      ((Charts.affineChart I c x J).open_source.mem_nhds hdom)] with v hv hdom'
    rw [Function.comp_apply, hv, Function.comp_apply, Charts.affineChart_apply]
    exact (extChartAt I c).right_inv ((Charts.mem_affineChart_source I).mp hdom')
  have hd := ((J.hasFDerivAt.comp 0 hgr).add_const (extChartAt I c x)).congr_of_eventuallyEq hcoord
  show (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ (P 0)
    (mfderiv 𝓘(ℝ, U) I P 0 u) = _
  have h := mfderiv_comp_apply 0 (mdifferentiableAt_extChartAt hsrc) hP u
  rw [mfderiv_eq_fderiv, hd.fderiv] at h
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hsrc]
  exact h.symm

end SmoothDynamics.Pesin

open MeasureTheory RenormalisationCLT.Pesin

namespace SmoothDynamics.Pesin.GapLinearData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {d du ds : ℕ} {σ a ε : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) σ a ε du ds)

local notation "V" => EuclideanSpace ℝ (Fin du)

omit [I.Boundaryless] in
/-- Moving from the ordinary chart to the matrix cocycle coordinates
identifies the tangent parametrization with the fast part of the frame. -/
theorem center_tangent (z : D.data.reg) {P : V → M} (hbase : P 0 = z)
    (htan : ∀ u : V,
      (trivializationAt E (TangentSpace I) (C.centre (C.pick z))).continuousLinearMapAt ℝ (P 0)
        (mfderiv 𝓘(ℝ, V) I P 0 u) = D.coord z (u, 0)) (u : V) :
    C.coordinates.euclideanCoordinates J (P 0) (mfderiv 𝓘(ℝ, V) I P 0 u) =
      D.data.frame z (u, 0) := by
  change J ((C.coordinates.equiv (P 0) : TangentSpace I (P 0) →L[ℝ] E)
    (mfderiv 𝓘(ℝ, V) I P 0 u)) = _
  rw [C.coordinates_eq, congrArg C.pick hbase, htan u]
  exact J.apply_symm_apply _

end SmoothDynamics.Pesin.GapLinearData
