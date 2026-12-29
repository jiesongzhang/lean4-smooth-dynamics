import TheoremBBridge.BowenDimension
import SmoothDynamics.PartialGrowth

/-!
# Testing exact dimension in a factor space

The atoms under consideration are subsets of the original probability
space. Two inclusions only after restriction to a conull set are enough
to compute the local dimension of their image law. There is no
injectivity hypothesis on the factor map.
-/

open MeasureTheory Filter Metric Set
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.EntropyDimension
open scoped Topology

namespace InvariantGraphs.Bowen

variable {X Z : Type} [MetricSpace Z] {φ : X → Z} {D : Set X}
    {x : X} {C : ℕ → Set X} {c d : ℝ}

/-- An ambient rectangle fits a pulled-back ball. -/
def FitsOver (φ : X → Z) (D : Set X) (x : X) (C : ℕ → Set X) (c : ℝ) : Prop :=
  ∃ u v : ℕ → ℝ, HasRate u (-c) ∧ HasRate v (-c) ∧
    ∀ᶠ n in atTop, (φ ⁻¹' ball (φ x) (u n)) ∩ D ⊆ C n ∧
      C n ∩ D ⊆ φ ⁻¹' ball (φ x) (v n)

variable [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure X} {ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem FitsOver.dimension (h : FitsOver φ D x C c) (hφ : MeasurePreserving φ μ ν)
    (hc : 0 < c) (hD : ∀ᵐ y ∂μ, y ∈ D)
    (hm : HasRate (fun n => μ.real (C n)) (d * -c)) : HasLocalDimension ν (φ x) d := by
  obtain ⟨u, v, hu, hv, hinc⟩ := h
  have hb (r : ℝ) : ν.real (ball (φ x) r) = μ.real (φ ⁻¹' ball (φ x) r) := by
    rw [measureReal_def, measureReal_def, hφ.measure_preimage measurableSet_ball.nullMeasurableSet]
  rw [mul_neg] at hm
  suffices HasLocalDimension ν (φ x) (d * c / c) by rwa [mul_div_cancel_right₀ _ hc.ne'] at this
  refine exponent_of_bounds (u := fun r => ν.real (ball (φ x) r))
    (fun _ _ hle => measureReal_mono (ball_subset_ball hle)) hc hu hv hm hm ?_ ?_
  · filter_upwards [hinc] with n hn
    rw [hb]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hD] with y hy using fun h => hn.2 ⟨h, hy⟩
  · filter_upwards [hinc] with n hn
    rw [hb]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hD] with y hy using fun h => hn.1 ⟨h, hy⟩

variable [SecondCountableTopology Z]

omit [IsProbabilityMeasure μ] in
/-- Pass the local dimension test from a.e. image point to the image
measure. Measurability need only be checked for one countable test. -/
theorem exact_of_image_points (hφ : MeasurePreserving φ μ ν)
    (hd : ∀ᵐ x ∂μ, HasLocalDimension ν (φ x) d) :
    InvariantGraphs.LedrappierYoung.Exact ν d := by
  let r (n : ℕ) := Real.exp (-(1 : ℝ) * n)
  have hr : HasRate r (-1) := hasRate_exp _
  let g (n : ℕ) (z : Z) := (n : ℝ)⁻¹ * Real.log (ν.real (ball z (r n)))
  have hg (n : ℕ) : Measurable (g n) := by
    have hm : MeasurableSet {q : Z × Z | dist q.2 q.1 < r n} :=
      measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
    exact (measurable_measure_prodMk_left (ν := ν) hm).ennreal_toReal.log.const_mul _
  have hl : ∀ᵐ z ∂ν, Tendsto (fun n => g n z) atTop (𝓝 (-d)) := by
    have hlim := measurableSet_tendsto (l := atTop) (𝓝 (-d)) hg
    have ht : ∀ᵐ z ∂μ.map φ, Tendsto (fun n => g n z) atTop (𝓝 (-d)) := by
      apply (ae_map_iff hφ.measurable.aemeasurable hlim).mpr
      filter_upwards [hd] with y hy
      simpa only [mul_neg, mul_one] using (HasExponent.hasRate hy zero_lt_one hr).2
    rwa [hφ.map_eq] at ht
  have h : ∀ᵐ z ∂ν, HasLocalDimension ν z d := by
    filter_upwards [hl, Measure.support_mem_ae] with z hz hs
    have hp : HasRate (fun n => ν.real (ball z (r n))) (-d) := by
      refine ⟨.of_forall fun n => ENNReal.toReal_pos ?_ (measure_ne_top _ _), hz⟩
      exact ((Measure.mem_support_iff_forall z).mp hs _ (ball_mem_nhds _ (Real.exp_pos _))).ne'
    simpa only [div_one] using localDimension_of_rates zero_lt_one hr hp
  exact ⟨h, SmoothDynamicsErgodic.dimensions_of_exact h⟩

theorem exact_of_pullback {P : X → ℕ → Set X} (hφ : MeasurePreserving φ μ ν)
    (hc : 0 < c) (hD : ∀ᵐ x ∂μ, x ∈ D)
    (hfit : ∀ᵐ x ∂μ, FitsOver φ D x (P x) c)
    (hm : ∀ᵐ x ∂μ, HasRate (fun n => μ.real (P x n)) (d * -c)) :
    InvariantGraphs.LedrappierYoung.Exact ν d := by
  apply exact_of_image_points hφ
  filter_upwards [hfit, hm] with x hx hr using hx.dimension hφ hc hD hr

end InvariantGraphs.Bowen
