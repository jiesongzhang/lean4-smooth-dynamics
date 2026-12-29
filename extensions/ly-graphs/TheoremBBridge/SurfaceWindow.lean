import TheoremBBridge.SurfaceJets
import TheoremBBridge.CJCover

/-!
# A common derivative tolerance for center jets and surfaces

The tolerance has to work for the second variation as well as the
two graph transforms. It depends on the conditioning of the eigenbasis,
and is independent of the lift, line field and invariant probability.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone
noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : Type} {r : Fin 3 → ℝ} {δ γ : ℝ}

theorem surface_tolerance (b : Coeff ≃L[ℝ] W) (A : W →L[ℝ] W)
    (hA : ∀ i, A (column b i) = r i • column b i)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hu : 1 < |r 2|) :
    ∃ ε > 0, ∀ D : X → W →L[ℝ] W, (∀ x, ‖D x - A‖ < ε) →
      ∃ δ γ : ℝ, Narrow (fun x => conjugate b (D x)) r δ γ ∧ 5 * δ < γ := by
  have hb : 0 < ‖b.toContinuousLinearMap‖ := by
    refine norm_pos_iff.mpr ?_
    intro h
    have he : b (1 : Coeff) = 0 := DFunLike.congr_fun h 1
    exact one_ne_zero (b.map_eq_zero_iff.mp he)
  obtain ⟨ε, hε, h⟩ := tolerance (X := X) b A hA hs hc hu (half_pos hb)
  refine ⟨ε, hε, fun D hD => ?_⟩
  obtain ⟨d, g, H, ha⟩ := h D hD
  have hh : 2 * d / g < 1 / 4 := by
    apply (mul_lt_mul_iff_right₀ hb).mp
    linarith only [ha]
  exact ⟨d, g, H, by linarith [(div_lt_iff₀ H.pos).mp hh, H.error]⟩

namespace CenterJet.Cover
variable [MetricSpace X] {f : X ≃ X} {D : X → Coeff →L[ℝ] Coeff}
    {π : Coeff → X} {F : Coeff ≃ₜ Coeff} {p : X → Coeff}
    (C : Cover π F f D)

include C in
theorem narrow (H : Narrow D r δ γ) : Narrow (fderiv ℝ F) r δ γ := by
  refine ⟨H.pos, H.error, H.small, H.gap, fun x v i => ?_⟩
  rw [C.derivative]
  exact H.rows _ _ _

include C in
theorem line (P : Line f D 1 p) : Line F.toEquiv (fderiv ℝ F) 1 (p ∘ π) := by
  refine ⟨P.cont.comp C.proj, fun x => P.norm _, fun x => P.axis _, fun x => ?_⟩
  change fderiv ℝ F x (p (π x)) = fderiv ℝ F x (p (π x)) 1 • p (π (F x))
  rw [C.derivative, C.intertwine]
  exact P.eq _

include C in
theorem acceleration (h : ∃ j : X → Coeff, Continuous j ∧ ∀ g : ℝ → Coeff,
    (∀ t, HasDerivAt g (p (π (g t))) t) →
      ContDiff ℝ 2 g ∧ ∀ t, HasDerivAt (fun s => p (π (g s))) (j (π (g t))) t) :
    SheetOrbit.HasAcceleration (p ∘ π) := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j ∘ π, hj.comp C.proj, h⟩

end CenterJet.Cover
end
end LedrappierYoung.StrongArc.Cone
