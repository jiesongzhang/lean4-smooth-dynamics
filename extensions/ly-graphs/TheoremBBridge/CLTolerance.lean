import TheoremBBridge.SlopeWindowBasis

/-! # Choosing one tolerance for the center circle and its two derivatives -/

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {X : Type}
    {r : Fin 3 → ℝ} {a ε : ℝ}

/-- The estimate `δ * a < ε` forces exact commutation on the lattice,
while the relative gap is used to differentiate twice along the leaf. -/
theorem circle_tolerance (b : Coeff ≃L[ℝ] W) (A : W →L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hu : 1 < |r 2|)
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ η > 0, ∀ D : X → W →L[ℝ] W, (∀ x, ‖D x - A‖ < η) →
      ∃ δ γ : ℝ, Narrow (fun x => conjugate b (D x)) r δ γ ∧ 5 * δ < γ ∧ δ * a < ε := by
  have hb : 0 < ‖b.toContinuousLinearMap‖ := b.norm_pos
  have hp : 0 < 2 * ‖b.toContinuousLinearMap‖ * (ε / a) := by positivity
  obtain ⟨η,hη,h⟩ := tolerance (X := X) b A hA hs (by rw [hc,abs_one]) hu
    (lt_min (half_pos hb) hp)
  refine ⟨η,hη,fun D hD => ?_⟩
  obtain ⟨δ,γ,H,hh⟩ := h D hD
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  have h₃ : 2 * δ / γ < 1/4 := by
    apply (mul_lt_mul_iff_right₀ hb).mp
    linarith only [h₁]
  refine ⟨δ,γ,H,by linarith [(div_lt_iff₀ H.pos).mp h₃,H.error],?_⟩
  rw [← mul_assoc] at h₂
  have h₄ := (mul_lt_mul_iff_right₀ (mul_pos (show (0:ℝ) < 2 by norm_num) hb)).mp h₂
  have hg : γ ≤ 1 := by linarith [H.gap 0 1 (by decide),abs_nonneg (r 0),show |r 1| = 1 by rw [hc,abs_one]]
  have h₅ : δ ≤ 2 * δ / γ := (le_div_iff₀ H.pos).mpr (by nlinarith [H.error])
  exact (lt_div_iff₀ ha).mp (h₅.trans_lt h₄)

end
end LedrappierYoung.StrongArc.Cone.Center
