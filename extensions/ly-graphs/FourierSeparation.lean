import FourierExamples

/-!
# Hausdorff separation for the two Fourier examples

The first graph measure has a fixed dimension gain. As the second
multiplier approaches the expanding eigenvalue, the upper bound for
the Hausdorff dimension of its entire graph tends to two.
-/

open MeasureTheory SmoothDynamics.GraphDimension
open Set Filter Topology Real
open scoped ENNReal LedrappierYoung.CatModel
open InvariantGraphs.ExampleCat

namespace LedrappierYoung.Fourier
noncomputable section

variable {a : ℝ}

/-- One interval of second multipliers works simultaneously for all sets
of positive outer Haar measure in the first graph's base. -/
theorem eventually_dimension_separation (d : Data) (ha : 1 < a) (hl : a < d.l) :
    ∀ᶠ b : ℝ in 𝓝[<] d.l, a < b ∧ b < d.l ∧
      dimH (range (lift d true b)) < lowerHD (haar.map (lift d false a)) ∧
      ∀ S : Set X, 0 < haar S →
        dimH (range (lift d true b)) < dimH (lift d false a '' S) := by
  have hgain := (strict_dimension d false ha hl).1
  have hlog := log_pos d.expanding
  have hc : ContinuousAt (fun b => ENNReal.ofReal (3 - ratio d b)) d.l :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.sub ((continuousAt_log (zero_lt_one.trans d.expanding).ne').div_const
        (log d.l)))
  have he : ENNReal.ofReal (3 - ratio d d.l) = ENNReal.ofReal 2 := by
    rw [ratio,div_self hlog.ne']
    norm_num
  have hlim : Tendsto (fun b => ENNReal.ofReal (3 - ratio d b)) (𝓝[<] d.l)
      (𝓝 (ENNReal.ofReal 2)) := by
    rw [← he]
    exact hc.continuousWithinAt
  filter_upwards [Ioo_mem_nhdsLT hl,hlim.eventually (gt_mem_nhds hgain)] with b hb hb'
  have hlt := (lift_dimH_le d true (ha.trans hb.1) hb.2).trans_lt hb'
  exact ⟨hb.1,hb.2,hlt,fun _ hS => hlt.trans_le
    (lowerHD_map_le_dimH_image (continuous_lift d false ha).measurable.aemeasurable hS)⟩

/-- Both smooth systems have the same two vertical exponents. -/
theorem eventually_separated_examples (d : Data) (ha : 1 < a) (hl : a < d.l) :
    ∀ᶠ b : ℝ in 𝓝[<] d.l, ∃ hab : a < b, b < d.l ∧
      Properties d false a b a (extension d ha (ha.trans hab) false) (lift d false a) ∧
      Properties d true a b b (extension d ha (ha.trans hab) true) (lift d true b) ∧
      dimH (range (lift d true b)) < lowerHD (haar.map (lift d false a)) ∧
      ∀ S : Set X, 0 < haar S →
        dimH (range (lift d true b)) < dimH (lift d false a '' S) := by
  filter_upwards [eventually_dimension_separation d ha hl] with b hb
  exact ⟨hb.1,hb.2.1,properties d ha hb.1 hb.2.1 false,
    properties d ha hb.1 hb.2.1 true,hb.2.2⟩

end
end LedrappierYoung.Fourier
