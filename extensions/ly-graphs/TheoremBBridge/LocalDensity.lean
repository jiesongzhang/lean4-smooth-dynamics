import TheoremBBridge.ApproxFlat
import TheoremBBridge.LocalBox

/-!
# Density of violations of angular Hölder estimates

The test is on all directions inside a shrinking base ball. The radius is
in the ambient torus metric. Signs of the representatives can be chosen
after the center, with no regularity or measurability assumption on them.
-/

open Set MeasureTheory Filter Metric
open scoped Topology ENNReal InnerProductSpace MeasureTheory
open SmoothDynamics.GraphDimension LedrappierYoung.StrongArc.Cone

namespace LedrappierYoung.Vertical
noncomputable section

open FlatTorus

local notation "W" => EuclideanSpace ℝ (Fin 3)

def angularFailure (μ : Measure Space) (v : Space → W) (x : Space) (β C r : ℝ) : ℝ :=
  μ.real (closedBall x r ∩ {y | C * dist x y ^ β < Real.arccos |⟪v x,v y⟫_ℝ|}) /
    μ.real (closedBall x r)

variable {μ : Measure Space} [IsProbabilityMeasure μ]

theorem angular_failure_of_gain {Y Z : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [MetricSpace Z] {g : Space → Y}
    {u : Space → Z} {B d : ℝ} (hg : Continuous g) (hd : 3 < d)
    (hg' : ENNReal.ofReal d ≤ lowerHD (μ.map g)) (hB : 0 < B)
    (hctrl : ∀ x y, dist (g x) (g y) ≤ B * max (dist x y) (dist (u x) (u y))) :
    ∀ᵐ x ∂μ, ∀ v : Space → W, (∀ y, dist (u x) (u y) ≤ Real.arccos |⟪v x,v y⟫_ℝ|) →
      ∀ β : ℝ, 3 / d < β → ∀ C : ℝ, Tendsto (angularFailure μ v x β C) (𝓝[>] 0) (𝓝 1) := by
  have h := Oscillation.ae_badHolderDensity_of_bound (by norm_num) hd
    (FlatTorus.ae_lowerMass μ) hg.measurable.aemeasurable hg' hB hctrl
  filter_upwards [h] with x hx v hv β hβ C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hx β hβ C) tendsto_const_nhds
    (fun r => ?_) (fun r => ?_)
  · exact div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_right _
      (fun y hy => lt_of_lt_of_le hy (hv y)))) measureReal_nonneg
  exact div_le_one_of_le₀ (measureReal_mono inter_subset_left) measureReal_nonneg

omit [IsProbabilityMeasure μ] in
theorem infinite_three_area {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {g : Space → Y} (hg : Continuous g)
    (h : ENNReal.ofReal 3 < lowerHD (μ.map g)) {S : Set Space} (hs : 0 < μ S) :
    ENNReal.ofReal 3 < dimH (g '' S) ∧ μH[(3 : ℝ)] (g '' S) = ⊤ := by
  have hh := h.trans_le (lowerHD_map_le_dimH_image hg.measurable.aemeasurable hs)
  let t : NNReal := ⟨3,by norm_num⟩
  refine ⟨hh,hausdorffMeasure_of_lt_dimH (d := t) ?_⟩
  simpa only [ENNReal.ofReal_coe_nnreal] using
    (show ENNReal.ofReal (t : ℝ) < dimH (g '' S) from hh)

end
end LedrappierYoung.Vertical
