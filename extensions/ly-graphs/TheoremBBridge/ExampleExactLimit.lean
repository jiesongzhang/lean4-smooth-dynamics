import TheoremBBridge.AmbientPointwise
import ConditionalDimension
import ProductGeometry
import SmoothDynamics.PartialGrowth

/-!
# Exact dimension from the two time scales in the toral example

At time n the shorter word has length floor((b/a)n). Its probability
contributes rate -(b/a)r to the mass estimate, while the full word
in the denominator contributes +r. Taking s near a and the error near
zero gives the upper local dimension at every exponent strictly above
the predicted value. The lower Hausdorff bound gives the opposite
inequality on a common full set.
-/

open MeasureTheory Filter Set Metric
open SmoothDynamics.GrowthTransport SmoothDynamics.GraphDimension
open SmoothDynamics.LocalDimension SmoothDynamicsErgodic
open InvariantGraphs.ProductGeometry InvariantGraphs.TwoSided.Counting
open scoped Topology ENNReal

namespace LedrappierYoung.CatModel

variable {a b r d u : ℝ}

/-- The margin for a strict upper estimate at exponent u is positive
at s = a, ε = 0. Move both parameters into the allowed open intervals. -/
private theorem strict_slack (ha : 0 < a) (hb : 0 < b)
    (hu : 2 + (1/b - 1/a)*(a-r) < u) :
    ∃ s ε : ℝ, 0 < s ∧ s < a ∧ 0 < ε ∧
      u * -(s*(b/a)) < -(s*(b/a)) + -ε + -a + (b/a)*(-r) - (0 + -r) := by
  let g (s : ℝ) := -(s*(b/a)) + -a + (b/a)*(-r) - (0 + -r) - u * -(s*(b/a))
  have he : g a = (u - (2 + (1/b - 1/a)*(a-r))) * b := by
    unfold g
    field_simp
    ring
  have hg : 0 < g a := he.symm ▸ mul_pos (sub_pos.mpr hu) hb
  have hc : Continuous g := by unfold g; fun_prop
  have hh : ∀ᶠ s in 𝓝[<] a, 0 < g s :=
    (hc.continuousAt.eventually_const_lt hg).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,h,⟨hs,hs'⟩⟩ := (hh.and (Ioo_mem_nhdsLT ha)).exists
  refine ⟨s,g s / 2,hs,hs',half_pos h,?_⟩
  unfold g at h ⊢
  linarith only [h]

variable {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]

/-- Interpolate the geometric sequence of lower bounds. Enlarge the
radii by a factor of two to use open balls in the interpolation lemma. -/
private theorem upper_of_word_rates {z : Z} {K C χ ε θ : ℝ} {P Q : ℕ → ℝ}
    (hχ : 0 < χ) (hθ : 0 < θ) (hd : 0 ≤ d) (hu : u < d)
    (hslack : u * -χ < -χ + -ε + -a + θ*(-r) - (0 + -r))
    (hK : 0 < K) (hC : 0 < C) (hp : HasRate P (-a)) (hq : HasRate Q (-r))
    (h : ∀ᶠ n : ℕ in atTop, Real.exp (-χ*n) * Real.exp (-ε*n) * P n * Q ⌊θ*n⌋₊ ≤
      C * ν.real (closedBall z (K * Real.exp (-χ*n))) * Q n) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Real.log (ν.real (closedBall z ρ)) / Real.log ρ ≤ d := by
  have hshort : HasRate (fun n : ℕ => Q ⌊θ*n⌋₊) (θ*(-r)) :=
    rate_subseq hq (tendsto_nat_floor_mul_atTop _ hθ)
      ((tendsto_nat_floor_mul_div_atTop hθ.le).comp tendsto_natCast_atTop_atTop)
  have hnum := (((hasRate_exp (-χ)).mul (hasRate_exp (-ε))).mul hp).mul hshort
  have hratio := hnum.div ((hasRate_const hC).mul hq)
  apply pointwise_upper hχ hu hd (show 0 < 2*K by positivity)
  filter_upwards [scale_le_of_rate hratio hslack, h, hq.1] with n hn hm hqn
  refine hn.trans ((div_le_iff₀ (mul_pos hC hqn)).mpr ?_)
  apply hm.trans
  have hrad : K * Real.exp (-χ*n) < 2*K * scale (-χ) n := by
    rw [scale,mul_comm (-χ)]
    exact mul_lt_mul_of_pos_right (by linarith only [hK]) (Real.exp_pos _)
  have hvol := measureReal_mono (μ := ν) (closedBall_subset_ball (x := z) hrad)
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_right hvol (mul_pos hC hqn).le

variable [BorelSpace Z] [CompactSpace Z]

private theorem exact_of_equal_bounds (h : PointwiseBounds ν d d) :
    InvariantGraphs.LedrappierYoung.Exact ν d := by
  have hloc : ∀ᵐ z ∂ν, HasLocalDimension ν z d := by
    filter_upwards [h] with z hz
    obtain ⟨hp,hlo,hhi,hl,_,hu⟩ := hz
    apply hasLocalDimension_iff_closedBall.mpr
    refine ⟨?_,tendsto_of_le_liminf_of_limsup_le hl hu hhi hlo⟩
    filter_upwards [self_mem_nhdsWithin] with ρ hρ using hp ρ hρ
  exact ⟨hloc, dimensions_of_exact hloc⟩

/-- Exact dimension of a probability satisfying the two-scale lower mass
estimate and the matching lower Hausdorff dimension bound. The constants,
rates and starting time may depend on the center and on both tolerances. -/
theorem exact_of_ball_lower (hb : 0 < b) (hba : b < a) (hr : 0 ≤ r) (hra : r < a)
    (hd : ENNReal.ofReal (2 + (1/b - 1/a)*(a-r)) ≤ lowerHD ν)
    (h : ∀ s ε : ℝ, 0 < s → s < a → 0 < ε → ∀ᵐ z ∂ν,
      ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∃ P Q : ℕ → ℝ, HasRate P (-a) ∧ HasRate Q (-r) ∧
        ∀ᶠ n : ℕ in atTop,
          Real.exp (-(s*(b/a))*n) * Real.exp (-ε*n) * P n * Q ⌊(b/a)*n⌋₊ ≤
            C * ν.real (closedBall z (K * Real.exp (-(s*(b/a))*n))) * Q n) :
    InvariantGraphs.LedrappierYoung.Exact ν (2 + (1/b - 1/a)*(a-r)) := by
  have ha := hr.trans_lt hra
  have hdpos : 0 < 2 + (1/b - 1/a)*(a-r) := add_pos_of_pos_of_nonneg zero_lt_two
    (mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hb hba.le))
      (sub_nonneg.mpr hra.le))
  refine exact_of_equal_bounds (PointwiseBounds.of_estimate hd ?_)
  intro d hdt
  obtain ⟨u,hu,hud⟩ := exists_between hdt
  obtain ⟨s,ε,hs,hs',hε,hslack⟩ := strict_slack ha hb hu
  filter_upwards [h s ε hs hs' hε] with z hz
  obtain ⟨K,C,hK,hC,P,Q,hp,hq,hm⟩ := hz
  have hθ := div_pos hb ha
  exact upper_of_word_rates (mul_pos hs hθ) hθ (hdpos.trans hdt).le hud hslack hK hC hp hq hm

end LedrappierYoung.CatModel
