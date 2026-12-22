/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.Frame
public import ErgodicTheory.TwoSided.Splitting

/-!
# Derivatives as matrix cocycles

Use the same frame at the common endpoint of two derivatives. This yields
an exact chain rule in coordinates even across boundaries of the chosen
Borel pieces. Both logarithmic integrability estimates hold after any
measurable pullback, including a graph section.
-/

@[expose] public section

open Bundle Manifold MeasureTheory ErgodicTheory
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace SmoothDynamics.Frame

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "T(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d n k : ℕ} {M N K X : Type*}
    [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace E(d) M] [IsManifold I(d) 1 M]
    [RiemannianBundle T(d,M)]
    [TopologicalSpace N] [MeasurableSpace N] [ChartedSpace E(n) N] [IsManifold I(n) 1 N]
    [RiemannianBundle T(n,N)]
    [TopologicalSpace K] [MeasurableSpace K] [ChartedSpace E(k) K] [IsManifold I(k) 1 K]
    [RiemannianBundle T(k,K)]

theorem mat_id (a : Choice d M) (x : M) : mat a a id x = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  simp [mat, mfderiv_id]

theorem mat_comp (a : Choice d M) (b : Choice n N) (c : Choice k K)
    {f : M → N} {g : N → K} (hf : ContMDiff I(d) I(n) 1 f) (hg : ContMDiff I(n) I(k) 1 g)
    (x : M) : mat a c (g ∘ f) x = (mat b c g (f x)).comp (mat a b f x) := by
  unfold mat
  rw [mfderiv_comp x (hg.mdifferentiable one_ne_zero _) (hf.mdifferentiable one_ne_zero _)]
  apply ContinuousLinearMap.ext
  intro v
  simp

/-- The matrix of a tangent map in the chosen frame. -/
def gen (a : Choice d M) (f : M → M) (x : M) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).symm (mat a a f x)

theorem to_gen (a : Choice d M) (f : M → M) (x : M) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (gen a f x) = mat a a f x :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).apply_symm_apply _

theorem gen_left_inv (a : Choice d M) (f : M ≃ M)
    (hf : ContMDiff I(d) I(d) 1 f) (hi : ContMDiff I(d) I(d) 1 f.symm) (x : M) :
    gen a f.symm (f x) * gen a f x = 1 := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (gen a f.symm (f x) * gen a f x) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) 1
  rw [map_mul, map_one, to_gen, to_gen]
  change (mat a a f.symm (f x)).comp (mat a a f x) = 1
  rw [← mat_comp a a a hf hi, (show (⇑f.symm ∘ ⇑f) = id from f.left_inv.id), mat_id]

theorem gen_inv (a : Choice d M) (f : M ≃ M) (hf : ContMDiff I(d) I(d) 1 f)
    (hi : ContMDiff I(d) I(d) 1 f.symm) (x : M) :
    (gen a f x)⁻¹ = gen a f.symm (f x) :=
  Matrix.inv_eq_left_inv (gen_left_inv a f hf hi x)

private theorem coeff_isometry :
    Isometry (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).symm := by
  apply isometry_iff_dist_eq.mpr
  intro u v
  rw [dist_eq_norm, ← Matrix.l2_opNorm_toEuclideanCLM, map_sub,
    StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply, dist_eq_norm]

variable [T2Space M] [CompactSpace M] [BorelSpace M] [MeasurableSpace X]

theorem gen_meas_integrable (a : Choice d M) {f : M → M} (hf : ContMDiff I(d) I(d) 1 f)
    {φ : X → M} (hφ : Measurable φ) (μ : Measure X) [IsFiniteMeasure μ] :
    Measurable (gen a f ∘ φ) ∧ IntegrableLogNorm (gen a f ∘ φ) μ := by
  obtain ⟨hm, C, _, hC⟩ := mat_spec a a hf
  have hm' : Measurable (gen a f ∘ φ) :=
    (coeff_isometry (d := d)).continuous.measurable.comp (hm.comp hφ)
  refine ⟨hm', Integrable.of_bound
    ((Real.continuous_posLog.measurable.comp hm'.norm).aestronglyMeasurable)
    (Real.posLog C) (Filter.Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
  apply Real.posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _))
  rw [← Matrix.l2_opNorm_toEuclideanCLM, Function.comp_apply, to_gen]
  exact hC _

/-- All analytic hypotheses of the matrix MET, uniformly for measurable
pullbacks. There is no assumption on Lyapunov exponents or invariance here. -/
theorem gen_spec (a : Choice d M) (f : M ≃ M) (hf : ContMDiff I(d) I(d) 1 f)
    (hi : ContMDiff I(d) I(d) 1 f.symm) {φ : X → M} (hφ : Measurable φ)
    (μ : Measure X) [IsFiniteMeasure μ] :
    (∀ x, ((gen a f ∘ φ) x).det ≠ 0) ∧ Measurable (gen a f ∘ φ) ∧
      IntegrableLogNorm (gen a f ∘ φ) μ ∧
      IntegrableLogNorm (fun x => ((gen a f ∘ φ) x)⁻¹) μ := by
  obtain ⟨hm, hI⟩ := gen_meas_integrable a hf hφ μ
  refine ⟨fun x => (Matrix.isUnit_det_of_left_inverse
    (gen_left_inv a f hf hi (φ x))).ne_zero, hm, hI, ?_⟩
  simp only [Function.comp_apply, gen_inv a f hf hi]
  exact (gen_meas_integrable a hi (hf.continuous.measurable.comp hφ) μ).2

end SmoothDynamics.Frame
