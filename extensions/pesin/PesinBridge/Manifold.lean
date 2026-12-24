import PesinBridge.Shift
import RenormalisationCLT.Pesin.Oseledets.Spectrum

/-! # An intrinsic hypothesis for the shifted construction

This entry point uses the spectrum of actual tangent vectors, for any
finite-dimensional model. It does not impose a choice of trivialization.
-/

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator
open RenormalisationCLT.Pesin

namespace SmoothDynamics.Pesin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

theorem exists_gap_frames (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic T μ) {σ a : ℝ} (hσ : σ < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I T x ∩ Ioi σ) a)
    (e : BorelTangentCoordinates I (M := M)) {d : ℕ}
    (J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ du ds : ℕ, 0 < du ∧ du + ds = d ∧ ∀ ε > 0,
      Nonempty (GapLinearData T.toHomeomorph.toMeasurableEquiv μ
        (e.matrixDerivative J T) σ a ε du ds) := by
  let A := e.matrixDerivative J T
  have hm : Measurable A := by
    rw [BorelSpace.measurable_eq (α := M)]
    exact e.measurable_matrixDerivative J T.contMDiff
  have hi : ErgodicTheory.IntegrableLogNorm (fun x => (A x)⁻¹) μ := by
    have h := he.toMeasurePreserving.integrable_comp_of_integrable
      (e.integrableLogNorm_matrixDerivative J μ T.symm.contMDiff)
    change Integrable (fun x => Real.posLog ‖e.matrixDerivative J T.symm (T x)‖) μ at h
    change Integrable (fun x => Real.posLog ‖(e.matrixDerivative J T x)⁻¹‖) μ
    simpa only [e.matrixDerivative_inv J] using h
  refine exists_gap_linearData (T := T.toHomeomorph.toMeasurableEquiv) he A hm
    (e.matrixDerivative_det_ne_zero J T) (e.integrableLogNorm_matrixDerivative J μ T.contMDiff)
    hi ⟨hσ, ?_⟩
  filter_upwards [hgap] with x hx
  let Q := e.euclideanCoordinates J x
  have hQ (v : TangentSpace I x) (hv : v ≠ 0) (c : ℝ) :
      HasLyapunovExp I T x v c ↔ HasForwardRate A T.toHomeomorph.toMeasurableEquiv x (Q v) c :=
    e.hasLyapunovExp_iff_matrix J T x v hv c
  obtain ⟨v, hv, hva⟩ := hx.1.1
  refine ⟨⟨Q v, (fun h => hv (Q.injective (h.trans Q.map_zero.symm))), (hQ v hv a).mp hva⟩, ?_⟩
  intro w c hw hc hrate
  have hn : Q.symm w ≠ 0 := fun h => hw (Q.symm.injective (h.trans Q.symm.map_zero.symm))
  refine hx.2 ⟨⟨Q.symm w, hn, (hQ _ hn c).mpr ?_⟩, hc⟩
  rwa [Q.apply_symm_apply]

end SmoothDynamics.Pesin
