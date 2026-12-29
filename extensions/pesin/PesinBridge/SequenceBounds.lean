import PesinBridge.SequenceCutoff
import PesinBridge.Atlas

/-!
# Bilateral step bounds on the regular set

The matrix cocycle in the adapted frame has uniform upper and inverse
bounds, independent of the base point.
-/

open Set Metric Bundle MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.L2Operator NNReal
open RenormalisationCLT.Pesin RenormalisationCLT.PesinCharts
open RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin.GapLinearData

section Matrix

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {μ : Measure X}
    {d du ds : ℕ} {σ a ε : ℝ} {A : X → Matrix (Fin d) (Fin d) ℝ}
    (D : GapLinearData T μ A σ a ε du ds)

/-- Reversing the scalar spectral shift in the forward direction. -/
theorem step_eq_smul (x : D.data.reg) :
    (D.step x).toContinuousLinearMap =
      Real.exp σ • (D.data.step x).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  change D.step x w = Real.exp σ • D.data.step x w
  apply (D.data.frame ⟨T x, (D.data.apply_mem_reg_iff x).2 x.property⟩).injective
  rw [D.step_eq, map_smul, D.data.step_eq]
  simp only [shift, act, map_smul, smul_apply, smul_smul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_smul]

/-- A uniform upper bound for the matrix cocycle controls the forward
linear steps, independently of the tempered frame-comparison function. -/
theorem forward_bound_of_matrix {C : ℝ} (hC : ∀ x, ‖A x‖ ≤ C) :
    ∃ B : ℝ, ∀ x, ‖(D.step x).toContinuousLinearMap‖ ≤ B := by
  refine ⟨Real.exp σ * (Real.sqrt 2 * Real.sqrt
    ((Real.exp (-σ) * C) ^ 2 + Real.exp (2 * (a - σ - ε)) + Real.exp (2 * ε))), ?_⟩
  intro x
  rw [D.step_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (D.data.norm_step_le x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  apply add_le_add_left
  apply add_le_add_left
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [shift, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hC x) (Real.exp_pos _).le

end Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- A single constant controls forward and inverse steps at all regular points. -/
theorem step_bounds (T : M ≃ₘ^1⟮I, I⟯ M) {μ : Measure M}
    (e : BorelTangentCoordinates I (M := M)) {d : ℕ}
    (J : E ≃L[ℝ] Eu d) {σ a ε : ℝ} {du ds : ℕ}
    (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
      (e.matrixDerivative J T) σ a ε du ds) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ x, ‖(D.step x).toContinuousLinearMap‖ ≤ K) ∧
      ∀ x, ‖(D.step x).symm.toContinuousLinearMap‖ ≤ K := by
  obtain ⟨G, hG⟩ := D.inverse_bound T e J
  obtain ⟨L, _, hL⟩ := RenormalisationCLT.Manifold.exists_norm_mfderiv_le T T.contMDiff
  let C := ‖J.toContinuousLinearMap‖ * (e.bound * (L : ℝ) * e.bound) *
    ‖J.symm.toContinuousLinearMap‖
  have hC (x : M) : ‖e.matrixDerivative J T x‖ ≤ C := by
    refine (e.norm_matrixDerivative_le J T x).trans ?_
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hL x) e.bound_pos.le) e.bound_pos.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨B, hB⟩ := D.forward_bound_of_matrix hC
  refine ⟨max 1 (max B G), le_max_left _ _, fun x =>
    (hB x).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro x
  exact (show ‖(D.step x).symm.toContinuousLinearMap‖ ≤ (G : ℝ) from hG x).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end SmoothDynamics.Pesin.GapLinearData
