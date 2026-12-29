import TheoremBBridge.SlopeWindowCone

/-!
# Local saturation from bounded backward differences

The coordinates of a plaque point in the center-unstable plane are its last
two displacements from the chosen origin. Any continuous family that stays
in the same weighted backward class therefore returns to the image of
every neighborhood of the origin. No transverse derivative of the family
is needed. This applies to both the strong arcs and the center curves.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone.SheetOrbit

noncomputable section

variable {F : Coeff ≃ₜ Coeff} {ρ : ℝ} {x y z : Coeff}
local notation "D" => ℝ × ℝ

/-- Oriented with the moving point on the left. -/
def Related (F : Coeff ≃ₜ Coeff) (ρ : ℝ) (y x : Coeff) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ρ^n * ‖F.symm^[n] y - F.symm^[n] x‖ ≤ C

theorem Related.trans (hzy : Related F ρ z y) (hyx : Related F ρ y x)
    (hρ : 0 ≤ ρ) : Related F ρ z x := by
  obtain ⟨C, hC⟩ := hzy
  obtain ⟨D', hD⟩ := hyx
  refine ⟨C + D', fun n => ?_⟩
  have h := dist_triangle (F.symm^[n] z) (F.symm^[n] y) (F.symm^[n] x)
  simp only [dist_eq_norm] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hρ n)).trans ?_
  rw [mul_add]
  exact add_le_add (hC n) (hD n)

/-- Characterization by the weighted class, including the explicit inverse
coordinates on its image. -/
structure Plane (F : Coeff ≃ₜ Coeff) (ρ : ℝ) (x : Coeff) (G : D → Coeff) : Prop where
  origin : G 0 = x
  continuous : Continuous G
  inside : ∀ p, Related F ρ (G p) x
  recover : ∀ y, Related F ρ y x → G (y 1 - x 1, y 2 - x 2) = y

variable {G : D → Coeff}

theorem Plane.saturated (H : Plane F ρ x G) (hρ : 0 ≤ ρ)
    {c : Coeff → ℝ → Coeff} (hc : Continuous (fun q : Coeff × ℝ => c q.1 q.2))
    (h0 : ∀ v, c v 0 = v) (h : ∀ v t, Related F ρ (c v t) v)
    (S : Set D) (hS : S ∈ 𝓝 (0 : D)) :
    ∀ᶠ q in 𝓝 (0 : (D) × ℝ), c (G q.1) q.2 ∈ G '' S := by
  let u (q : (D) × ℝ) := c (G q.1) q.2
  have hu : Continuous u := hc.comp ((H.continuous.comp continuous_fst).prodMk continuous_snd)
  let v (q : (D) × ℝ) := (u q 1 - x 1, u q 2 - x 2)
  have hv : Continuous v :=
    (((continuous_apply 1).comp hu).sub continuous_const).prodMk
      (((continuous_apply 2).comp hu).sub continuous_const)
  have hv0 : v 0 = 0 := by simp [v, u, h0, H.origin]
  have ht : Tendsto v (𝓝 0) (𝓝 0) := hv0 ▸ hv.tendsto 0
  filter_upwards [ht.eventually hS] with q hq
  exact ⟨v q, hq, H.recover (u q) ((h _ _).trans (H.inside q.1) hρ)⟩

end
end LedrappierYoung.StrongArc.Cone.SheetOrbit
