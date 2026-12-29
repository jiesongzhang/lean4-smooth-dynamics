import TheoremBBridge.ExampleMass

/-!
# Local concentration above the oscillation exponent

Localize both in the domain and in the target. In particular, neither
injectivity nor a lower Lipschitz bound for the map is required.
The two ball centers may be chosen independently at each scale.
-/

open Set Metric MeasureTheory Real
open scoped ENNReal

namespace LedrappierYoung.Oscillation
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetricSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
  {g : X → Y} {D L U ρ θ K C δ R r : ℝ}

theorem local_concentration (hvol : Regular μ D L U ρ) (hθ : 0 < θ)
    (hK : 0 < K) (hC : 0 ≤ C)
    (hu : ∀ x y, dist (g x) (g y) ≤ C * dist x y ^ θ)
    (ho : ∀ x R, 0 < R → R ≤ ρ → ∃ y, dist y x ≤ R/2 ∧ K * R ^ θ ≤ dist (g y) (g x))
    {β M : ℝ} (ht : θ < β) (hM : 0 < M) :
    ∃ d B ε : ℝ, D < d ∧ 0 < B ∧ 0 < ε ∧ ∀ x : X, ∀ z : Y, ∀ r : ℝ, 0 < r → r < ε →
      μ.real (closedBall x r ∩ g ⁻¹' closedBall z (M * r ^ β)) ≤ B * r ^ d := by
  obtain ⟨δ,hδ,hs,hk⟩ := select_scale hθ hK C
  have hl := hvol.lower
  have hU := hvol.upper
  have hρ := hvol.radius
  have hk' : U / (U + L * δ ^ D) < 1 :=
    (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))
  obtain ⟨d,B,ε,hd,hB,hε,h⟩ := drop_exponent (D := D) (by positivity : 0 < U * 2 ^ D)
    hθ ht hδ (by linarith) (by positivity) hk' (by positivity : 0 < K / 8 / M)
  refine ⟨d,B,min ε (ρ/2),hd,hB,lt_min hε (by positivity),?_⟩
  intro x z r hr hr'
  let S := closedBall x r ∩ g ⁻¹' closedBall z (M * r ^ β)
  let f := fun R => μ.real (thickening R S)
  obtain ⟨hrε,hr₁⟩ := lt_min_iff.mp hr'
  have hinit : f r ≤ U * 2 ^ D * r ^ D := by
    have hs₀ : thickening r S ⊆ thickening r (id ⁻¹' closedBall x r) := by
      exact thickening_subset_of_subset r inter_subset_left
    exact (measureReal_mono hs₀).trans (initial_mass hvol (g := id) (fun _ _ => le_rfl)
      x hr (by linarith))
  have step (R : ℝ) (hR : 0 < R) (hR' : R ≤ r) (hb : r ^ β ≤ K / 8 / M * R ^ θ) :
      f (δ * R) ≤ U / (U + L * δ ^ D) * f R := by
    have hh : R ≤ ρ := by linarith
    have hsmall : M * r ^ β ≤ K / 8 * R ^ θ := by
      rw [div_mul_eq_mul_div] at hb
      exact (le_div_iff₀' hM).mp hb
    exact restricted_loss hvol hθ hK hC hu hδ hs hk hR hh hsmall
      (fun y => ho y R hR hh) z (S := S) inter_subset_right
  obtain ⟨R,hR,hf⟩ := h r hr hrε f hinit step
  exact (measureReal_mono (self_subset_thickening hR S)).trans hf

end
end LedrappierYoung.Oscillation
