import TheoremBBridge.SlopeUnstableSmooth

/-! A direct derivative-neighbourhood criterion for regular strong graphs. -/

open MeasureTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Backward

noncomputable section

variable {B : ℕ → Coeff → Coeff} {ρ a K s t : ℝ}

def diag (r : Fin 3 → ℝ) : Coeff →L[ℝ] Coeff :=
  ContinuousLinearMap.pi (fun i => r i • ContinuousLinearMap.proj i)

theorem bounds_of_narrow (F : Coeff ≃ₜ Coeff) (hF : ContDiff ℝ 1 F)
    {r : Fin 3 → ℝ} {δ γ : ℝ} (H : Narrow (fderiv ℝ F) r δ γ)
    (hs : |r 0| ≤ 1) (hc : |r 1| = 1) :
    ∃ ρ K : ℝ, ρ + δ < |r 2| ∧ Bounds (diff F) ρ (r 2) K := by
  let ρ := (1+|r 2|)/2
  have hδ := H.error
  have hg := H.gap 1 2 (by decide)
  have hp : 1+δ < ρ := by unfold ρ; linarith [H.small]
  have hf : ρ+δ < |r 2| := by unfold ρ; linarith [H.small]
  have hρ : 0 < ρ := by linarith
  have ha : 0 < |r 2| := by linarith
  let K := max ((1+δ)/ρ) ((ρ+δ)/|r 2|)
  have h0 : 0 < K := lt_max_of_lt_left (by positivity)
  have h1 : K < 1 := max_lt ((div_lt_one hρ).mpr hp) ((div_lt_one ha).mpr hf)
  have hlt : 1+δ ≤ K*ρ := (div_le_iff₀ hρ).mp (le_max_left _ _)
  have hgt : ρ+δ ≤ K*|r 2| := (div_le_iff₀ ha).mp (le_max_right _ _)
  have hb (v w : Coeff) (i : Fin 3) :
      |F v i - F w i - r i * (v i - w i)| ≤ δ * ‖v-w‖ := by
    have hd (x : Coeff) (_ : x ∈ (univ : Set Coeff)) :
        ‖fderiv ℝ F x - diag r‖ ≤ δ :=
      ContinuousLinearMap.opNorm_le_bound _ hδ.le fun v => by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
        rw [Real.norm_eq_abs]
        exact H.rows x v j
    exact (coeff_le (F v - F w - diag r (v-w)) i).trans
      (convex_univ.norm_image_sub_le_of_norm_fderiv_le'
        (fun x _ => hF.differentiable one_ne_zero x) hd (mem_univ w) (mem_univ v))
  refine ⟨ρ,K,hf,by linarith,by linarith,by linarith,h0.le,h1,by simp [diff],?_,?_⟩
  · intro n v w i hi
    have hr : |r i| ≤ 1 := by
      fin_cases i
      · exact hs
      · exact hc.le
      · contradiction
    simp only [diff,Pi.sub_apply,sub_sub_sub_cancel_right]
    have hi' : |v i - w i| ≤ ‖v-w‖ := coeff_le (v-w) i
    have he : |r i * (v i - w i)| ≤ ‖v-w‖ := by
      rw [abs_mul]
      exact (mul_le_mul hr hi' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h := abs_add_le (F v i - F w i - r i * (v i-w i)) (r i * (v i-w i))
    rw [sub_add_cancel] at h
    exact (h.trans (add_le_add (hb v w i) he)).trans
      ((show δ * ‖v-w‖ + ‖v-w‖ = (1+δ)*‖v-w‖ by ring).trans_le
        (mul_le_mul_of_nonneg_right hlt (norm_nonneg _)))
  intro n v w
  rw [sub_sub_sub_comm,← mul_sub]
  simp only [diff,Pi.sub_apply,sub_sub_sub_cancel_right]
  exact (hb v w 2).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end
end LedrappierYoung.StrongArc.Cone.Backward
