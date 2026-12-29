import PesinBridge.Shift
import RenormalisationCLT.Pesin.Charts.ManifoldLinearData

/-! # Uniform bounds on inverse steps in adapted coordinates at a gap -/

open Bundle MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.L2Operator NNReal
open RenormalisationCLT.Pesin RenormalisationCLT.PesinCharts

namespace SmoothDynamics.Pesin.GapLinearData

section Matrix

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {μ : Measure X}
    {d du ds : ℕ} {σ a ε : ℝ} {A : X → Matrix (Fin d) (Fin d) ℝ}
    (D : GapLinearData T μ A σ a ε du ds)

/-- In the common frame the scalar shift reverses sign under inversion. -/
theorem step_symm_eq (x : D.data.reg) :
    (D.step x).symm.toContinuousLinearMap =
      Real.exp (-σ) • (D.data.step x).symm.toContinuousLinearMap := by
  have hstep (w) : D.data.step x w = Real.exp (-σ) • D.step x w := by
    apply (D.data.frame ⟨T x, (D.data.apply_mem_reg_iff x).2 x.property⟩).injective
    rw [D.data.step_eq, map_smul, D.step_eq]
    simp only [shift, act, map_smul, smul_apply]
  apply ContinuousLinearMap.ext
  intro z
  change (D.step x).symm z = Real.exp (-σ) • (D.data.step x).symm z
  apply (D.data.step x).injective
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, hstep,
    ContinuousLinearEquiv.apply_symm_apply]

/-- A uniform inverse bound in the original coordinates gives one in every
adapted frame, independently of the tempered comparison constant. -/
theorem inverse_bound_of_matrix (hA : ∀ x, (A x).det ≠ 0)
    {C : ℝ} (hC : ∀ x, ‖(A x)⁻¹‖ ≤ C) :
    ∃ G : ℝ≥0, ∀ x, ‖(D.step x).symm.toContinuousLinearMap‖₊ ≤ G := by
  let B := Real.exp (-σ) * (Real.sqrt 2 * Real.sqrt
    (Real.exp (-(2 * (a - σ - ε))) + (Real.exp σ * C) ^ 2 + Real.exp (-(2 * ε))))
  refine ⟨⟨B, by unfold B; positivity⟩, fun x => ?_⟩
  change ‖(D.step x).symm.toContinuousLinearMap‖ ≤ B
  rw [D.step_symm_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (D.data.norm_step_symm_le x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  apply add_le_add_left
  apply add_le_add_right
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [shift_inverse hA, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hC x) (Real.exp_pos _).le

end Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- Compactness bounds the inverse derivative uniformly in the chosen
Borel coordinates, hence also the inverse steps in the adapted frames. -/
theorem inverse_bound (T : M ≃ₘ^1⟮I, I⟯ M) {μ : Measure M}
    (e : BorelTangentCoordinates I (M := M)) {d : ℕ}
    (J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {σ a ε : ℝ} {du ds : ℕ}
    (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
      (e.matrixDerivative J T) σ a ε du ds) :
    ∃ G : ℝ≥0, ∀ x, ‖(D.step x).symm.toContinuousLinearMap‖₊ ≤ G := by
  obtain ⟨L, _, hL⟩ := RenormalisationCLT.Manifold.exists_norm_mfderiv_le T.symm T.symm.contMDiff
  let C := ‖J.toContinuousLinearMap‖ * (e.bound * (L : ℝ) * e.bound) *
    ‖J.symm.toContinuousLinearMap‖
  apply D.inverse_bound_of_matrix (e.matrixDerivative_det_ne_zero J T) (C := C)
  intro x
  rw [e.matrixDerivative_inv J]
  refine (e.norm_matrixDerivative_le J T.symm (T x)).trans ?_
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hL (T x)) e.bound_pos.le) e.bound_pos.le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (norm_nonneg _)

end SmoothDynamics.Pesin.GapLinearData
