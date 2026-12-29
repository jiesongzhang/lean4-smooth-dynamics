import TheoremBBridge.ExampleStableArea

/-!
# From expanding-line length to graph mass

The expanding parameters giving points in a graph ball sweep out an
area of comparable size after a stable translation of order the radius.
The stable Lipschitz estimate keeps all these translates in a fixed
enlargement of the original ball.
-/

open Set MeasureTheory Metric
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

/-- A lower bound for the mass of an ambient graph ball in terms of
ordinary length in the expanding parameter. Both constants are uniform
over all centers and all radii up to one. -/
theorem stable_product (h : GraphProperties F (sectionMap i c) a b c) (hc : 1 < c) :
    ∃ A C : ℝ, 0 < A ∧ 1 ≤ C ∧ ∀ (x : X) (r : ℝ), 0 < r → r ≤ 1 →
      r * volume.real {u : ℝ | |u| < 1 ∧
        dist (sectionMap i c (E u x)) (sectionMap i c x) ≤ r} ≤
        A * haar.real (sectionMap i c ⁻¹' closedBall (sectionMap i c x) (C*r)) := by
  obtain ⟨K,hK,hg⟩ := stable_graph h hc
  refine ⟨8,1+K,by norm_num,le_add_of_nonneg_right hK.le,fun x r hr hr' =>
    stable_area x hr hr' ?_ (fun _ hu => hu.1) ?_ ?_⟩
  · exact (isOpen_lt continuous_abs continuous_const).measurableSet.inter
      (isClosed_le ((h.continuous.comp (continuous_orbit x)).dist continuous_const)
        continuous_const).measurableSet
  · exact (isClosed_closedBall.preimage h.continuous).measurableSet
  intro u hu w hw
  rw [mem_preimage,mem_closedBall,add_mul,one_mul,add_comm]
  have ht := hg (E u x) w
  rw [abs_of_pos hw.1] at ht
  exact (dist_triangle _ (sectionMap i c (E u x)) _).trans
    (add_le_add (ht.trans (mul_le_mul_of_nonneg_left hw.2 hK.le)) hu.2)

end
end LedrappierYoung.CatModel
