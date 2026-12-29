import TheoremBBridge.ExampleHolderBox
import SmoothDynamics.TransverseDimension

/-!
# Haar local dimension and uniform base control
-/

open Set Filter Metric Topology MeasureTheory Real
open SmoothDynamics.TransverseDimension
open InvariantGraphs.ExampleCat

namespace LedrappierYoung.CatModel
noncomputable section

theorem haar_exponent (x : X) :
    LowerExponent (fun r => haar.real (closedBall x r)) 2 := by
  apply lowerExponent_of_hasExponent
  constructor
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    rw [measureReal_def,haar_closedBall,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    positivity
  · apply log_limit_of_power_sandwich (K := 1) (C := 4) one_pos (by norm_num)
    intro r hr hr'
    refine ⟨?_,haar_closedBall_bound x r hr⟩
    rw [measureReal_def,haar_closedBall,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      one_mul,rpow_two,sq]
    exact mul_self_le_mul_self hr.le (le_min hr' (by linarith))

theorem cat_lip : ∃ K, LipschitzWith K T := by
  let K : ℝ := max (2*lam) (2*(lam-2)*lam)
  have hp := zero_lt_one.trans one_lt_lam
  have hK : 0 ≤ K := le_max_of_le_left (by positivity)
  refine ⟨⟨K,hK⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  obtain ⟨h₁,h₂⟩ := coordinate_growth x y 1
  simp only [Function.iterate_one,pow_one,← mul_assoc] at h₁ h₂
  rw [Prod.dist_eq]
  exact max_le (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
    (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

end
end LedrappierYoung.CatModel
