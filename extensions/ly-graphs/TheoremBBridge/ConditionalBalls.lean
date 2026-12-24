module

public import InvariantGraphs.Comparison
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Ball masses of conditional laws

A finite conditional kernel can be evaluated measurably on balls centered at
its argument. Its almost-sure constancy along its own samples, combined with
disintegration, puts almost every point in the support of its own law.
No smoothness, dimension formula or additional positivity assumption is used.
-/

@[expose] public section

open MeasureTheory Metric Filter
open scoped Topology

namespace InvariantGraphs.ConditionalLaw

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} {σ : X → Measure X}

theorem ball_measurable (D : ConditionalLaw μ σ) (r : ℝ) :
    Measurable fun x => (σ x).real (ball x r) := by
  let κ : ProbabilityTheory.Kernel X X :=
    ⟨σ, Measure.measurable_of_measurable_coe σ D.measurable⟩
  have ht : MeasurableSet {p : X × X | dist p.2 p.1 < r} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
    (κ := κ) ht D.finite).ennreal_toReal

theorem ae_ball_pos_at (D : ConditionalLaw μ σ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂μ, 0 < (σ x).real (ball x r) := by
  have hm : MeasurableSet {x | ¬ 0 < (σ x).real (ball x r)} :=
    (measurableSet_lt measurable_const (D.ball_measurable r)).compl
  rw [ae_iff, ← D.total _ hm]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [D.own] with x hx
  refine ae_iff.mp (show ∀ᵐ y ∂σ x, 0 < (σ y).real (ball y r) from ?_)
  have hs : ∀ᵐ y ∂σ x, y ∈ (σ x).support := Measure.support_mem_ae
  filter_upwards [hx, hs] with y hy hy'
  rw [hy]
  let := D.finite x
  exact ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall y).mp hy' _ (ball_mem_nhds y hr)).ne'
    (measure_ne_top _ _)

theorem ae_ball_pos (D : ConditionalLaw μ σ) :
    ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → 0 < (σ x).real (ball x r) := by
  have h : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < (σ x).real (ball x (1 / ((n : ℝ) + 1))) :=
    ae_all_iff.mpr fun n => D.ae_ball_pos_at (by positivity)
  filter_upwards [h] with x hx r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  let := D.finite x
  exact (hx n).trans_le (measureReal_mono (ball_subset_ball hn.le))

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N]
  [SecondCountableTopology M] [SecondCountableTopology N]
  {m : Measure M} {ν : Measure N} {π : N → M} {σ : N → Measure N} {τ : M → Measure M}

theorem mass_pos_of_projection (up : ConditionalLaw ν σ) (base : ConditionalLaw m τ)
    (hπ : Measurable π) (hmap : ν.map π = m) :
    ∀ᵐ z ∂ν, ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < (σ z).real (ball z r) ∧ 0 < (τ (π z)).real (ball (π z) r) := by
  have hb : ∀ᵐ z ∂ν, ∀ r : ℝ, 0 < r → 0 < (τ (π z)).real (ball (π z) r) := by
    apply ae_of_ae_map (p := fun x => ∀ r : ℝ, 0 < r → 0 < (τ x).real (ball x r))
      hπ.aemeasurable
    rw [hmap]
    exact base.ae_ball_pos
  filter_upwards [up.ae_ball_pos, hb] with z hu hd
  filter_upwards [self_mem_nhdsWithin] with r hr using ⟨hu r hr, hd r hr⟩

end InvariantGraphs.ConditionalLaw
