import TheoremBBridge.ExampleLoss
import TheoremBBridge.ExampleDropPower

/-!
# A strict mass exponent gain from two-sided oscillation

A graph over a regular metric base has an upper mass bound with
exponent strictly larger than the base dimension. This uses only the
geometry of the section. The base need not be a manifold or a group.
-/

open Set Metric MeasureTheory Real
open scoped ENNReal

namespace LedrappierYoung.Oscillation
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetricSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
  {g : X → Y} {D L U ρ θ K C δ R r : ℝ}

omit [BorelSpace X] [SecondCountableTopology X] in
theorem initial_mass (hvol : Regular μ D L U ρ) (hg : ∀ x y, dist x y ≤ dist (g x) (g y))
    (x : X) (hr : 0 < r) (hr' : 2*r ≤ ρ) :
    μ.real (thickening r (g ⁻¹' closedBall (g x) r)) ≤ U * 2 ^ D * r ^ D := by
  have hs : thickening r (g ⁻¹' closedBall (g x) r) ⊆ closedBall x (2*r) := by
    intro y hy
    obtain ⟨p,hp,hyp⟩ := mem_thickening_iff.mp hy
    rw [mem_closedBall,two_mul]
    exact (dist_triangle _ p _).trans (add_le_add hyp.le ((hg _ _).trans hp))
  refine ((measureReal_mono hs).trans (hvol.bounds x _ (by positivity) hr').2).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc]

/-- Uniform local upper mass bound with some exponent strictly larger than D. -/
theorem power_mass (hvol : Regular μ D L U ρ) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hK : 0 < K) (hC : 0 ≤ C)
    (hg : ∀ x y, dist x y ≤ dist (g x) (g y))
    (hu : ∀ x y, dist (g x) (g y) ≤ C * dist x y ^ θ)
    (ho : ∀ x R, 0 < R → R ≤ ρ → ∃ y, dist y x ≤ R/2 ∧ K * R ^ θ ≤ dist (g y) (g x)) :
    ∃ d B ε : ℝ, D < d ∧ 0 < B ∧ 0 < ε ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r < ε →
      μ.real (g ⁻¹' closedBall (g x) r) ≤ B * r ^ d := by
  obtain ⟨δ,hδ,hs,hk⟩ := select_scale hθ.1 hK C
  have hl := hvol.lower
  have hU := hvol.upper
  have hρ := hvol.radius
  have hk' : U / (U + L * δ ^ D) < 1 :=
    (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))
  obtain ⟨d,B,ε,hd,hB,hε,h⟩ := drop_power (D := D) (by positivity : 0 < U * 2 ^ D)
    hθ.1 hθ.2 hδ (by linarith) (by positivity) hk' (by positivity : 0 < K/8)
  refine ⟨d,B,min ε (ρ/2),hd,hB,lt_min hε (by positivity),?_⟩
  intro x r hr hr'
  let A := g ⁻¹' closedBall (g x) r
  let f := fun R => μ.real (thickening R A)
  obtain ⟨hrε,hr₁⟩ := lt_min_iff.mp hr'
  have step (R : ℝ) (hR : 0 < R) (hR' : R ≤ r) (hb : r ≤ K / 8 * R ^ θ) :
      f (δ * R) ≤ U / (U + L * δ ^ D) * f R := by
    have hh : R ≤ ρ := by linarith
    exact loss hvol hθ.1 hK hC hu hδ hs hk hR hh hb (fun y => ho y R hR hh) _
  obtain ⟨R,hR,hf⟩ := h r hr hrε f (initial_mass hvol hg x hr (by linarith)) step
  exact (measureReal_mono (self_subset_thickening hR A) (measure_ne_top μ _)).trans hf

end
end LedrappierYoung.Oscillation
