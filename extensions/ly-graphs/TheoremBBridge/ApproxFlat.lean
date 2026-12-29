import TheoremBBridge.ApproxVolume
import TheoremBBridge.RegularityTorus

/-!
# Approximate irregularity on the flat torus

A lower dimension bound for the graph measure implies an obstruction
for the observed coordinate simultaneously at every supercritical
Hölder exponent. The reference volume is the flat Lebesgue probability.
-/

open MeasureTheory Filter
open scoped Topology ENNReal
open SmoothDynamics.GraphDimension

namespace LedrappierYoung.StrongArc.Cone.FlatTorus
noncomputable section

variable {μ : Measure Space} [IsFiniteMeasure μ] {Y : Type*}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {f : Space → Y} {d : ℝ}

theorem ae_lowerMass (μ : Measure Space) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, Oscillation.LowerMass μ 3 x := by
  obtain ⟨_,_,_,h⟩ := regular_lebesgue
  exact h.ae_lowerMass (by norm_num) μ

theorem ae_badHolderDensity_one (hf : Measurable f) (hd : 3 < d)
    (hgain : ENNReal.ofReal d ≤ lowerHD (μ.map (fun x => (x,f x)))) :
    ∀ᵐ x ∂μ, ∀ β : ℝ, 3/d < β → ∀ C : ℝ,
      Tendsto (Oscillation.badHolderDensity μ f x β C) (𝓝[>] 0) (𝓝 1) :=
  Oscillation.ae_badHolderDensity_one_of_graph (by norm_num) hd (ae_lowerMass μ) hf hgain

theorem ae_badDensity_one (hf : Measurable f)
    (hgain : ENNReal.ofReal 3 < lowerHD (μ.map (fun x => (x,f x)))) :
    ∀ᵐ x ∂μ, ∀ C : ℝ,
      Tendsto (Oscillation.badDensity μ f x C) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨s,hs,hs'⟩ := exists_between hgain
  have ht := (hs'.trans_le le_top).ne
  have hd := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) ht).mp hs
  have h := ae_badHolderDensity_one hf hd (μ := μ) (by
    rw [ENNReal.ofReal_toReal ht]; exact hs'.le)
  filter_upwards [h] with x hx C
  rw [show Oscillation.badDensity μ f x C = Oscillation.badHolderDensity μ f x 1 C by
    funext r; simp only [Oscillation.badHolderDensity,Oscillation.badDensity,Real.rpow_one]]
  exact hx 1 ((div_lt_one (lt_trans (by norm_num) hd)).mpr hd) C

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
