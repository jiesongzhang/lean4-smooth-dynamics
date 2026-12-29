import TheoremBBridge.ExampleMass
import PesinBridge.GraphBallDistribution
import SmoothDynamics.GraphDimension
import SmoothDynamics.GraphPacking

/-!
# Hausdorff gain on every set of positive base measure

The power bound applies to arbitrary metric images that do not decrease
distances. It only requires a point realizing a large excursion near each
center, with no connectedness hypothesis on the base.
-/

open Set Metric MeasureTheory Real
open scoped ENNReal

namespace LedrappierYoung.Oscillation
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetricSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
  {g : X → Y} {D L U ρ θ K C δ R r : ℝ}

open InvariantGraphs SmoothDynamics.GraphDimension SmoothDynamics.GraphPacking

/-- Oscillation on a connected subset of each ball is a sufficient condition. -/
theorem power_mass_of_excursion (hvol : Regular μ D L U ρ) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hK : 0 < K) (hC : 0 ≤ C)
    (hg : ∀ x y, dist x y ≤ dist (g x) (g y))
    (hu : ∀ x y, dist (g x) (g y) ≤ C * dist x y ^ θ)
    (ho : ∀ r : ℝ, 0 < r → r ≤ ρ → ∀ x, Excursion g x r (K * r ^ θ)) :
    ∃ d B ε : ℝ, D < d ∧ 0 < B ∧ 0 < ε ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r < ε →
      μ.real (g ⁻¹' closedBall (g x) r) ≤ B * r ^ d := by
  apply power_mass hvol hθ (by positivity : 0 < K / 2 ^ θ) hC hg hu
  intro x R hR hR'
  obtain ⟨S,_,_,hs,y,hy,h⟩ := ho (R/2) (by positivity) (by linarith) x
  refine ⟨y,(mem_ball.mp (hs hy)).le,?_⟩
  rw [Real.div_rpow hR.le (by norm_num)] at h
  rwa [div_mul_eq_mul_div,mul_div_assoc]

variable [MeasurableSpace Y] [BorelSpace Y]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem gain_of_power_bound (hm : Measurable g) (hD : 0 ≤ D)
    (h : ∃ d B ε : ℝ, D < d ∧ 0 < B ∧ 0 < ε ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r < ε →
      μ.real (g ⁻¹' closedBall (g x) r) ≤ B * r ^ d) :
    ENNReal.ofReal D < lowerHD (μ.map g) ∧
    ∀ S : Set X, 0 < μ S → ENNReal.ofReal D < dimH (g '' S) := by
  obtain ⟨d,B,ε,hd,hB,hε,hp⟩ := h
  have hh : ENNReal.ofReal D < lowerHD (μ.map g) := by
    apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hD.trans_lt hd)).mpr hd)
    refine le_iInf fun S => le_iInf fun hS => le_iInf fun hs => ?_
    rw [Measure.map_apply hm hS] at hs
    apply le_dimH_of_block_ball_bound hm MeasurableSet.univ hB hε (μ := μ)
    · intro x _ q hq hq'
      rw [inter_univ]
      exact hp x q hq hq'
    · rwa [inter_univ]
  exact ⟨hh,fun _ hS => hh.trans_le (lowerHD_map_le_dimH_image hm.aemeasurable hS)⟩

theorem strict_gain (hvol : Regular μ D L U ρ) (hD : 0 ≤ D) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hK : 0 < K) (hC : 0 ≤ C) (hm : Measurable g)
    (hg : ∀ x y, dist x y ≤ dist (g x) (g y))
    (hu : ∀ x y, dist (g x) (g y) ≤ C * dist x y ^ θ)
    (ho : ∀ x R, 0 < R → R ≤ ρ → ∃ y, dist y x ≤ R/2 ∧ K * R ^ θ ≤ dist (g y) (g x)) :
    ENNReal.ofReal D < lowerHD (μ.map g) ∧
    ∀ S : Set X, 0 < μ S → ENNReal.ofReal D < dimH (g '' S) :=
  gain_of_power_bound hm hD (power_mass hvol hθ hK hC hg hu ho)

end
end LedrappierYoung.Oscillation
