import TheoremBBridge.ExampleGap
import TheoremBBridge.ExampleHolderBox
import TheoremBBridge.ExampleHaarGraphs
import PesinBridge.GraphBallDistribution
import SmoothDynamics.GraphDimension

/-!
# Strict Hausdorff gain for the graph of every positive Haar set

The Frostman estimate holds at every center, uniformly in the radius.
This proof of strictness uses the two power estimates directly. It
does not require an entropy identity or exact dimensionality.
-/

open Set Filter Metric Topology Real MeasureTheory
open scoped ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section

open SmoothDynamics.GraphDimension

variable {a b c : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

theorem regular_haar : Oscillation.Regular haar 2 1 4 1 := by
  refine ⟨one_pos, by norm_num, one_pos, fun x r hr hr' => ⟨?_,haar_closedBall_bound x r hr⟩⟩
  rw [measureReal_def,haar_closedBall,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      one_mul,rpow_two,sq]
  exact mul_self_le_mul_self hr.le (le_min hr' (by linarith))

theorem uniform_frostman (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) :
    ∃ d B ε : ℝ, 2 < d ∧ 0 < B ∧ 0 < ε ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r < ε →
      (haar.map (sectionMap i c)).real (closedBall (sectionMap i c x) r) ≤ B * r ^ d := by
  obtain ⟨K,hK,ho⟩ := graph_excursions h
  obtain ⟨C,hC⟩ := graph_holder h hc hl
  obtain ⟨d,B,ε,hd,hB,hε,hp⟩ := Oscillation.power_mass_of_excursion
    regular_haar (exponent_mem hc hl) hK C.property
    (g := sectionMap i c) (fun x y => by rw [Prod.dist_eq]; exact le_max_left _ _) hC.dist_le ho
  refine ⟨d,B,ε,hd,hB,hε,fun x r hr hr' => ?_⟩
  rw [measureReal_def,Measure.map_apply h.continuous.measurable measurableSet_closedBall]
  exact hp x r hr hr'

theorem strict_dimension (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) :
    ENNReal.ofReal 2 < lowerHD (haar.map (sectionMap i c)) ∧
    ∀ S : Set X, 0 < haar S → ENNReal.ofReal 2 < dimH (sectionMap i c '' S) := by
  obtain ⟨d,B,ε,hd,hB,hε,hp⟩ := uniform_frostman h hc hl
  have hm := h.continuous.measurable
  have hh : ENNReal.ofReal 2 < lowerHD (haar.map (sectionMap i c)) := by
    apply lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < d) |>.mpr hd)
    refine le_iInf fun S => le_iInf fun hS => le_iInf fun hs => ?_
    rw [Measure.map_apply hm hS] at hs
    apply le_dimH_of_block_ball_bound hm MeasurableSet.univ hB hε (μ := haar)
    · intro x _ q hq hq'
      have hu := hp x q hq hq'
      rw [measureReal_def,Measure.map_apply hm measurableSet_closedBall] at hu
      rw [inter_univ]
      exact hu
    · rwa [inter_univ]
  exact ⟨hh,fun _ hS => hh.trans_le (lowerHD_map_le_dimH_image hm.aemeasurable hS)⟩

end
end LedrappierYoung.CatModel
