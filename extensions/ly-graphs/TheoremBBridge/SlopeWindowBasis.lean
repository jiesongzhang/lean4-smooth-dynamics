import TheoremBBridge.SlopeWindowUnique

/-!
# Choosing the size of a perturbation of a diagonalizable action

All constants are uniform over the base and include the condition
of the chosen eigenbasis. Eigenvalues are allowed to be signed.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone

variable {X : Type} {f : X ≃ X} {r : Fin 3 → ℝ} {δ γ : ℝ}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def column (b : Coeff ≃L[ℝ] W) (i : Fin 3) : W := b (Pi.single i 1)

noncomputable def conjugate (b : Coeff ≃L[ℝ] W) (A : W →L[ℝ] W) : Coeff →L[ℝ] Coeff :=
  b.symm.toContinuousLinearMap.comp (A.comp b.toContinuousLinearMap)

theorem diagonal (b : Coeff ≃L[ℝ] W) (A : W →L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i) (v : Coeff) (i : Fin 3) :
    b.symm (A (b v)) i = r i * v i := by
  have hu (j : Fin 3) : b.symm (A (b (Pi.single j 1))) = r j • Pi.single j 1 := by
    rw [show A (b (Pi.single j 1)) = r j • b (Pi.single j 1) from hA j,map_smul,
      ContinuousLinearEquiv.symm_apply_apply]
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum,map_smul,hu,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji.symm]
  simp

private theorem row_error (b : Coeff ≃L[ℝ] W) (A D : W →L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i)
    (hd : ‖b.symm.toContinuousLinearMap‖ * ‖D - A‖ * ‖b.toContinuousLinearMap‖ ≤ δ)
    (v : Coeff) (i : Fin 3) :
    |conjugate b D v i - r i * v i| ≤ δ * ‖v‖ := by
  rw [← diagonal b A hA]
  change |b.symm (D (b v)) i - b.symm (A (b v)) i| ≤ _
  refine (coeff_le (b.symm (D (b v)) - b.symm (A (b v))) i).trans ?_
  rw [← map_sub]
  refine (b.symm.toContinuousLinearMap.le_opNorm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  simp only [mul_assoc]
  refine mul_le_mul_of_nonneg_left (((D-A).le_opNorm _).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (b.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)

theorem tolerance (b : Coeff ≃L[ℝ] W) (A : W →L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hu : 1 < |r 2|) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ D : X → W →L[ℝ] W, (∀ x, ‖D x - A‖ < ε) →
      ∃ δ γ : ℝ, Narrow (fun x => conjugate b (D x)) r δ γ ∧
        2 * (‖b.toContinuousLinearMap‖ * (2 * δ / γ)) < η := by
  let γ := min (1 - |r 0|) (|r 2| - 1)
  have hg : 0 < γ := lt_min (sub_pos.mpr hs) (sub_pos.mpr hu)
  have hgap (i j : Fin 3) (h : i < j) : |r i| + γ ≤ |r j| := by
    have h₁ : γ ≤ 1 - |r 0| := min_le_left _ _
    have h₂ : γ ≤ |r 2| - 1 := min_le_right _ _
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num <;> linarith
  let B := ‖b.toContinuousLinearMap‖
  have hB : 0 ≤ B := norm_nonneg _
  let δ := min (γ/4) (η*γ / (4*(1+B)))
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  let K := ‖b.symm.toContinuousLinearMap‖ * B
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) hB
  refine ⟨δ/(1+K),by positivity,?_⟩
  intro D hD
  refine ⟨δ,γ,⟨hg, hd, ?_,hgap,?_⟩,?_⟩
  · linarith [show δ ≤ γ/4 from min_le_left _ _]
  · intro x v i
    refine row_error b A (D x) hA ?_ v i
    rw [mul_right_comm]
    have hl := (lt_div_iff₀' (by positivity : 0 < 1+K)).mp (hD x)
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _)) hl.le
  have h₂ := (le_div_iff₀' (by positivity : 0 < 4*(1+B))).mp
    (show δ ≤ η*γ / (4*(1+B)) from min_le_right _ _)
  change 2 * (B * (2 * δ / γ)) < η
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hg]
  nlinarith

end LedrappierYoung.StrongArc.Cone
