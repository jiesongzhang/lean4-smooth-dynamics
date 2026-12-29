import PesinBridge.LinearFast
import PesinBridge.Manifold

/-!
# Intrinsic description of the fast space

The backward derivative test uses the Riemannian norm. Uniform comparison
with the Borel coordinates only changes the multiplicative constant, so the
rate and threshold are unchanged.
-/

open Bundle Filter MeasureTheory
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.PesinCharts

namespace SmoothDynamics.Pesin

private theorem transfer_decay {f g : ℕ → ℝ} {C r : ℝ} (hc : 0 ≤ C)
    (h : ∀ n, f n ≤ C * g n)
    (hg : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, g n ≤ B * Real.exp (-r * n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, f n ≤ B * Real.exp (-r * n) := by
  obtain ⟨B, hB, he⟩ := hg
  refine ⟨C * B, mul_nonneg hc hB, ?_⟩
  filter_upwards [he] with n hn
  rw [mul_assoc]
  exact (h n).trans (mul_le_mul_of_nonneg_left hn hc)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {d du ds : ℕ}

/-- A fixed exponential rate is independent of the uniformly bounded choice
of tangent coordinates, including for the zero vector. -/
theorem decay_iff_euclidean (e : BorelTangentCoordinates I (M := M))
    (J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (x : ℕ → M)
    (v : ∀ n, TangentSpace I (x n)) (r : ℝ) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ‖e.euclideanCoordinates J (x n) (v n)‖ ≤ B * Real.exp (-r * n)) ↔
    (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ‖v n‖ ≤ B * Real.exp (-r * n)) := by
  constructor
  · apply transfer_decay (mul_nonneg e.bound_pos.le (norm_nonneg J.symm.toContinuousLinearMap))
    intro n
    rw [mul_assoc]
    let w := e.euclideanCoordinates J (x n) (v n)
    have h : (e.equiv (x n)).symm (J.symm w) = v n := by
      simp [w, BorelTangentCoordinates.euclideanCoordinates]
    calc
      ‖v n‖ = ‖(e.equiv (x n)).symm (J.symm w)‖ := congrArg norm h.symm
      _ ≤ _ := ((e.equiv (x n)).symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul (e.norm_symm_le _) (J.symm.toContinuousLinearMap.le_opNorm w)
          (norm_nonneg _) e.bound_pos.le)
  · apply transfer_decay (mul_nonneg (norm_nonneg J.toContinuousLinearMap) e.bound_pos.le)
    intro n
    rw [mul_assoc]
    exact (J.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((e.equiv (x n)).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (e.norm_equiv_le _) (norm_nonneg _))) (norm_nonneg _))

variable [MeasurableSpace M] [BorelSpace M] {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M}
  {e : BorelTangentCoordinates I (M := M)} {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  {σ a ε τ : ℝ}

/-- The horizontal subspace of a regular frame consists exactly of the
tangent vectors with backward derivative decay faster than τ. -/
theorem GapLinearData.frame_fast_iff_tangent
    (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
      (e.matrixDerivative J T) σ a ε du ds)
    (hlo : σ + 2 * ε ≤ τ) (hhi : τ < a - ε)
    (z : D.data.reg) (v : TangentSpace I (z : M)) :
    (∃ u, D.data.frame z (u, 0) = e.euclideanCoordinates J (z : M) v) ↔
    ∃ r : ℝ, τ < r ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n : ℕ in atTop, ‖mfderiv I I (T.symm^[n]) (z : M) v‖ ≤ B * Real.exp (-r * n) := by
  rw [D.frame_fast_iff (e.matrixDerivative_det_ne_zero J T) hlo hhi]
  have h (n : ℕ) :
      act (bwdIt (e.matrixDerivative J T) T.toHomeomorph.toMeasurableEquiv n z)
        (e.euclideanCoordinates J z v) =
      e.euclideanCoordinates J (T.symm^[n] (z : M)) (mfderiv I I (T.symm^[n]) (z : M) v) := by
    have hm : bwdIt (e.matrixDerivative J T) T.toHomeomorph.toMeasurableEquiv n z =
        e.matrixDerivative J (T.symm^[n]) z :=
      e.cocycle_inv_eq_matrixDerivative_symm_iterate J T n z
    rw [hm]
    exact e.matrixDerivative_apply_coordinates J _ _ _
  simp_rw [h]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  exact decay_iff_euclidean e J (fun n => T.symm^[n] (z : M))
    (fun n => mfderiv I I (T.symm^[n]) (z : M) v) r

end SmoothDynamics.Pesin
