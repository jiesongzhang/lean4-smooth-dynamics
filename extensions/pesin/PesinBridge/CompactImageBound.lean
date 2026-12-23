module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# A quantitative volume bound using approximations of compact images

At each accuracy one may choose an entirely different map. Only the
location of the inverse image of the target and the Jacobian on this
inverse image matter.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Metric Set Filter Topology
open scoped ENNReal ContDiff

namespace InvariantGraphs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (κ : Measure V) [IsAddHaarMeasure κ]
    {S T : Set V} {J : ℝ}

/-- Bound the measure of a compact target by the volume of its pullback.
There is no derivative estimate on the inverse. -/
theorem measure_le_of_pullback_det (hT : IsCompact T)
    (e : V ≃ₜ V) (he : ContDiff ℝ 1 e)
    (hJ : ∀ x ∈ e.symm '' T, |LinearMap.det (fderiv ℝ e x : V →ₗ[ℝ] V)| ≤ J) :
    κ T ≤ ENNReal.ofReal J * κ (e.symm '' T) := by
  have hW := (hT.image e.symm.continuous).measurableSet
  have hD : ∀ x ∈ e.symm '' T, HasFDerivWithinAt e (fderiv ℝ e x) (e.symm '' T) x :=
    fun x _ => ((he.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt
  have hArea := lintegral_abs_det_fderiv_eq_addHaar_image κ hW hD e.injective.injOn
  simp only [image_image, Homeomorph.apply_symm_apply, image_id'] at hArea
  rw [← hArea, ← setLIntegral_const]
  exact setLIntegral_mono' hW fun x hx => ENNReal.ofReal_le_ofReal (hJ x hx)

/-- If each thickening of the source contains an inverse image of the
target with uniformly bounded forward determinant, the same comparison
holds between the two compact sets themselves. -/
theorem measure_le_of_compact_approx (hS : IsCompact S) (hT : IsCompact T)
    (he : ∀ r > (0 : ℝ), ∃ e : V ≃ₜ V, ContDiff ℝ 1 e ∧
      e.symm '' T ⊆ thickening r S ∧
      ∀ x ∈ e.symm '' T, |LinearMap.det (fderiv ℝ e x : V →ₗ[ℝ] V)| ≤ J) :
    κ T ≤ ENNReal.ofReal J * κ S := by
  have hlim : Tendsto (fun r => κ (thickening r S)) (𝓝[>] 0) (𝓝 (κ S)) :=
    tendsto_measure_thickening_of_isClosed
      ⟨1, one_pos, (hS.isBounded.thickening (δ := 1)).measure_lt_top.ne⟩ hS.isClosed
  refine ge_of_tendsto (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal J) hlim
    (Or.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨e, hc, hsub, hJ⟩ := he r hr
  exact (measure_le_of_pullback_det κ hT e hc hJ).trans
    (mul_le_mul_right (measure_mono hsub) _)

end InvariantGraphs
