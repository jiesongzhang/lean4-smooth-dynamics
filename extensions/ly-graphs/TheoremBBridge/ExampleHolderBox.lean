import TheoremBBridge.ExampleHolder
import TheoremBBridge.ExampleHaar
import SmoothDynamics.GraphPacking

/-!
# The lower covering estimate for the cat graphs

Torus balls have quadratic Haar mass. A connected expanding segment
inside each ball gives an excursion at the full oscillation exponent.
Integrating the resulting multiplicity bound applies to covers with
centers anywhere in the ambient projective bundle.
-/

open Real Set Filter Metric MeasureTheory
open scoped NNReal ENNReal Topology
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open SmoothDynamics.GraphPacking

namespace InvariantGraphs.ExampleCat
noncomputable section

theorem haar_closedBall (x : X) (r : ℝ) :
    haar (closedBall x r) = ENNReal.ofReal (min 1 (2*r)) * ENNReal.ofReal (min 1 (2*r)) := by
  obtain ⟨x,y⟩ := x
  change ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))
    (closedBall (x,y) r) = _
  rw [← closedBall_prod_same,Measure.prod_prod,AddCircle.volume_closedBall,AddCircle.volume_closedBall]

theorem haar_closedBall_bound (x : X) (r : ℝ) (hr : 0 < r) :
    haar.real (closedBall x r) ≤ 4 * r ^ (2 : ℝ) := by
  rw [measureReal_def,haar_closedBall,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    rpow_two]
  exact (mul_le_mul (min_le_right _ _) (min_le_right _ _) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem haar_ball_bound (x : X) (r : ℝ) (hr : 0 < r) :
    haar.real (ball x r) ≤ 4 * r ^ (2 : ℝ) :=
  (measureReal_mono ball_subset_closedBall).trans (haar_closedBall_bound x r hr)

end
end InvariantGraphs.ExampleCat

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {F : X × Plane ≃ₜ X × Plane} {g : X → X × Plane}

theorem graph_excursions (h : GraphProperties F g a b c) :
    ∃ k > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x : X, Excursion g x r (k * r ^ exponent c) := by
  obtain ⟨K,_,hK,_,hb⟩ := ambient_bounds h
  refine ⟨K/2,by positivity,fun r hr hr' x => ?_⟩
  let _ : Nonempty {u : ℝ // |u| < r} := ⟨0,by simpa using hr⟩
  have hh := (mul_lt_mul_of_pos_right (half_lt_self hK)
    (rpow_pos_of_pos hr (exponent c))).trans_le (hb x r hr hr').1
  unfold ambientOsc at hh
  obtain ⟨⟨u,hu⟩,hud⟩ := exists_lt_of_lt_ciSup hh
  refine ⟨(fun v => E v x) '' Ioo (-r) r,
    isPreconnected_Ioo.image _ (continuous_orbit x).continuousOn,
    ⟨0,⟨neg_neg_of_pos hr,hr⟩,E_zero x⟩,?_,E u x,⟨u,abs_lt.mp hu,rfl⟩,hud.le⟩
  rintro _ ⟨t,ht,rfl⟩
  have ht' := abs_lt.mpr ht
  rw [mem_ball,local_distance (ht'.le.trans hr')]
  linarith

/-- Multiplication by the ambient three-dimensional volume factor leaves
the same power of the radius as the oscillation. -/
theorem graph_cover_lower (h : GraphProperties F g a b c) :
    ∃ k > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ 1 →
      k * r ^ exponent c ≤ (minCoverCard (range g) r : ℝ) * r ^ 3 := by
  obtain ⟨K,hK,he⟩ := graph_excursions h
  have hp : LipschitzWith 1 (Prod.fst : X × Plane → X) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one,one_mul,Prod.dist_eq]
    exact le_max_left _ _
  refine ⟨K/32,by positivity,fun r hr hr' => ?_⟩
  obtain ⟨S,hS,hcov⟩ := exists_minCover (isCompact_range h.continuous).totallyBounded hr
  have hm := cover_mass h.continuous hp h.right_inverse haar_ball_bound hr
    (show 0 ≤ K * r ^ exponent c by positivity)
    (fun x (_ : x ∈ (univ : Set X)) => he r hr hr' x) hcov
  rw [probReal_univ,mul_one,hS,NNReal.coe_one,rpow_two] at hm
  linarith only [hm]

end
end LedrappierYoung.CatModel
