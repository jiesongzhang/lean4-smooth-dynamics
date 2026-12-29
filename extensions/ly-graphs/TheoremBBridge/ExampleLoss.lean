import TheoremBBridge.ExampleHoles

/-!
# Mass loss on a regular metric base

When a graph ball cuts across a definite oscillation at scale R,
every point in its δR-thickening has a nearby hole of radius δR.
The two-sided ball bounds convert these holes to a fixed mass loss.
-/

open Set Metric MeasureTheory Real
open scoped ENNReal

namespace LedrappierYoung.Oscillation
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetricSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
  {g : X → Y} {D L U ρ θ K C δ R r : ℝ}

/-- Local two-sided volume estimates on closed balls. -/
structure Regular (μ : Measure X) (D L U ρ : ℝ) : Prop where
  lower : 0 < L
  upper : 0 < U
  radius : 0 < ρ
  bounds : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ ρ →
    L * r ^ D ≤ μ.real (closedBall x r) ∧ μ.real (closedBall x r) ≤ U * r ^ D

/-- One loss step for every subset of the indicated graph-ball preimage. -/
theorem restricted_loss (hvol : Regular μ D L U ρ) (hθ : 0 < θ) (hK : 0 < K) (hC : 0 ≤ C)
    (hu : ∀ x y, dist (g x) (g y) ≤ C * dist x y ^ θ)
    (hδ : 0 < δ) (hs : δ < 1/4) (hk : 3*C*δ^θ ≤ K/4)
    (hR : 0 < R) (hR' : R ≤ ρ) (hr : r ≤ K/8 * R^θ)
    (ho : ∀ x, ∃ y, dist y x ≤ R/2 ∧ K * R ^ θ ≤ dist (g y) (g x))
    (z : Y) {S : Set X} (hS : S ⊆ g ⁻¹' closedBall z r) : μ.real (thickening (δ*R) S) ≤
      U / (U + L * δ ^ D) * μ.real (thickening R S) := by
  let T := fun t => thickening t S
  have hl := hvol.lower
  have hu' := hvol.upper
  have hsub : δ*R ≤ R := mul_le_of_le_one_left hR.le (by linarith)
  have hm : MeasurableSet (T (δ*R)) := isOpen_thickening.measurableSet
  have hlow (x : X) (hx : x ∈ T (δ*R)) :
      L * (δ*R)^D ≤ μ.real (closedBall x R ∩ (T R \ T (δ*R))) := by
    obtain ⟨y,hy⟩ := restricted_hole hθ hK hC hu hδ hs hk hR hr (ho x) hS hx
    exact (hvol.bounds y _ (by positivity) (hsub.trans hR')).1.trans (measureReal_mono hy)
  have h := count_pairs hm (by positivity) (by positivity : 0 ≤ U * R ^ D)
    hlow (fun y => (hvol.bounds y R hR hR').2)
  rw [measureReal_sdiff (show T (δ*R) ⊆ T R from thickening_mono hsub _) hm,
    Real.mul_rpow hδ.le hR.le] at h
  change μ.real (T (δ * R)) ≤ U / (U + L * δ ^ D) * μ.real (T R)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hR D)
  linarith

theorem loss (hvol : Regular μ D L U ρ) (hθ : 0 < θ) (hK : 0 < K) (hC : 0 ≤ C)
    (hu : ∀ x y, dist (g x) (g y) ≤ C * dist x y ^ θ)
    (hδ : 0 < δ) (hs : δ < 1/4) (hk : 3*C*δ^θ ≤ K/4)
    (hR : 0 < R) (hR' : R ≤ ρ) (hr : r ≤ K/8 * R^θ)
    (ho : ∀ x, ∃ y, dist y x ≤ R/2 ∧ K * R ^ θ ≤ dist (g y) (g x))
    (z : Y) : μ.real (thickening (δ*R) (g ⁻¹' closedBall z r)) ≤
      U / (U + L * δ ^ D) * μ.real (thickening R (g ⁻¹' closedBall z r)) :=
  restricted_loss hvol hθ hK hC hu hδ hs hk hR hR' hr ho z (Subset.refl _)

end
end LedrappierYoung.Oscillation
