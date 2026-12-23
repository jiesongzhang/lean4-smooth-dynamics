module

public import SmoothDynamics.GraphPacking
public import PesinBridge.GraphBallBase

/-!
# Lower box dimension from excursions on a base absolutely continuous for Hausdorff measure

The measure restricted to a suitable positive-measure block satisfies an
upper power bound on *all* balls. The proof can then apply graph packing
at every exponent below the base dimension and take its limit.
-/

@[expose] public section

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal MeasureTheory
open SmoothDynamics.GraphPacking

namespace InvariantGraphs

variable {X Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ] {d s : ℝ}

/-- A measurable restriction of positive mass has a uniform Frostman bound.
A ball with center outside the selected set either misses the set or can be
recentered in it at the expense of a factor two in the radius. -/
theorem exists_frostman_restrict_of_ac_hausdorff (hvol : μ ≪ (μH[d] : Measure X))
    (hs : 0 ≤ s) (hsd : s < d) :
    ∃ E : Set X, MeasurableSet E ∧ 0 < μ E ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ∀ r : ℝ, 0 < r → (μ.restrict E).real (ball x r) ≤ C * r ^ s := by
  obtain ⟨E, hE, hbound⟩ := exists_uniform_radius
    (ae_closedBall_le_rpow_of_ac_hausdorff hvol hsd)
  obtain ⟨δ, hδ, hsmall⟩ := (nhdsGT_basis 0).eventually_iff.mp hbound
  let C := max ((2 : ℝ) ^ s) (((δ / 2) ^ s)⁻¹)
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨toMeasurable μ E, measurableSet_toMeasurable _ _, by rwa [measure_toMeasurable],
    C, hC, fun x r hr => ?_⟩
  rw [Measure.restrict_toMeasurable (measure_ne_top μ E),
    measureReal_restrict_apply measurableSet_ball]
  rcases lt_or_ge r (δ / 2) with h | h
  · rcases (ball x r ∩ E).eq_empty_or_nonempty with he | ⟨y, hy, hyE⟩
    · rw [he, measureReal_empty]
      exact mul_nonneg hC.le (Real.rpow_nonneg hr.le _)
    have hi : ball x r ∩ E ⊆ closedBall y (2 * r) := by
      intro z hz
      rw [mem_closedBall, two_mul]
      exact (dist_triangle_right _ _ x).trans
        (add_le_add (mem_ball.mp hz.1).le (mem_ball.mp hy).le)
    refine (measureReal_mono hi).trans ((hsmall ⟨by positivity, by linarith⟩ y hyE).trans ?_)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hu : μ.real (ball x r ∩ E) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hb : 1 ≤ ((δ / 2) ^ s)⁻¹ * r ^ s :=
      (one_le_inv_mul₀ (by positivity)).mpr (Real.rpow_le_rpow (by positivity) h hs)
    exact (hu.trans hb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

variable [MetricSpace Z] {φ : X → Z} {p : Z → X} {K : ℝ≥0} {t : ℝ}

/-- Almost sure excursions imply the lower box bound without a global
density bound on the original measure. This includes base dimension zero. -/
theorem window_packing (hφ : Continuous φ) (hp : LipschitzWith K p)
    (hid : Function.LeftInverse p φ) (hvol : μ ≪ (μH[d] : Measure X)) (ht : t < 1)
    (ho : ∀ θ : ℝ, t < θ → θ < 1 → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      Excursion φ x r (r ^ θ)) :
    ENNReal.ofReal (d + 1 - t) ≤ lowerBoxDim (range φ) := by
  rcases le_or_gt d 0 with hd | hd
  · have hv : ∀ x : X, ∀ r : ℝ, 0 < r → μ.real (ball x r) ≤ 1 * r ^ (0 : ℝ) := by
      intro x r _
      rw [Real.rpow_zero, one_mul]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact (ENNReal.ofReal_le_ofReal (show d + 1 - t ≤ 0 + 1 - t by linarith only [hd])).trans
      (lowerBoxDim_graph hφ hp hid hv ht ho)
  have hlim : Tendsto (fun s : ℝ => s + 1 - t) (𝓝[<] d) (𝓝 (d + 1 - t)) :=
    ((continuous_id.add continuous_const).sub continuous_const).continuousWithinAt
  apply le_of_tendsto (ENNReal.tendsto_ofReal hlim)
  filter_upwards [Ioo_mem_nhdsLT hd] with s hs
  obtain ⟨E, _, hE, C, _, hv⟩ :=
    exists_frostman_restrict_of_ac_hausdorff hvol hs.1.le hs.2
  let : NeZero (μ.restrict E) := ⟨mt Measure.restrict_eq_zero.mp hE.ne'⟩
  exact lowerBoxDim_graph hφ hp hid hv ht
    (fun θ hθ hθ' => ae_restrict_of_ae (ho θ hθ hθ'))

end InvariantGraphs
