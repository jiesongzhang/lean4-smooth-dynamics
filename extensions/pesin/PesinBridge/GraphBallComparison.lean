module

public import SmoothDynamics.ConditionalTower
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A conditional comparison of graph and base balls

A bound for the conditional mass of a graph ball can be averaged against
a *lower* bound for the conditional mass of a base ball. The centers at
which one has both estimates may depend on the conditional sample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Metric Topology
open scoped ENNReal NNReal MeasureTheory
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower

namespace InvariantGraphs

variable {X Y Z : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mZ : MeasurableSpace Z] {μ : Measure X} [IsFiniteMeasure μ] {a : X → Z}

private theorem lintegral_law_apply (ha : Measurable a) {S : Set X} (hS : MeasurableSet S) :
    (∫⁻ y, law μ a y S ∂μ) = μ S := by
  have h := comp_restrict_trim (μ := μ) ha.comap_le MeasurableSet.univ
  rw [Measure.restrict_univ, Measure.restrict_univ] at h
  change (∫⁻ y, condExpKernel μ (mZ.comap a) y S ∂μ) = _
  rw [← lintegral_trim ha.comap_le (measurable_condExpKernel hS),
    ← Measure.bind_apply hS (condExpKernel μ (mZ.comap a)).aemeasurable, h]

/-- Compare two events by averaging an almost sure conditional comparison. -/
theorem measureReal_le_of_law_le (ha : Measurable a) {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ y ∂μ, (law μ a y).real S ≤ C * (law μ a y).real T) :
    μ.real S ≤ C * μ.real T := by
  have hi : μ S ≤ ENNReal.ofReal C * μ T := by
    rw [← lintegral_law_apply ha hS, ← lintegral_law_apply ha hT,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [h] with y hy
    have he := ENNReal.ofReal_le_ofReal hy
    rw [measureReal_def, measureReal_def, ENNReal.ofReal_mul hC,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
    exact he
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ T)) hi
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at he
  exact he

variable [MetricSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [MeasurableEq Z] {φ : X → Y} {p : Y → X} {K : ℝ≥0}

/-- Single-scale comparison. The two conditional bounds need only hold at
centers in the block. Neither the block nor its image need be saturated. -/
theorem graph_ball_mass_le (hφ : Measurable φ) (hp : LipschitzWith K p)
    (hid : Function.LeftInverse p φ) (ha : Measurable a)
    {P : Set X} (hP : MeasurableSet P) {x : X} {r L U : ℝ}
    (hL : 0 < L) (hU : 0 ≤ U)
    (hl : ∀ z ∈ P, L ≤ (law μ a z).real (closedBall z r))
    (hu : ∀ z ∈ P, (law μ a z).real (φ ⁻¹' closedBall (φ z) (2 * r)) ≤ U) :
    μ.real ((φ ⁻¹' closedBall (φ x) r) ∩ P) ≤
      U / L * μ.real (closedBall x ((K + 1 : ℝ) * r)) := by
  let S := (φ ⁻¹' closedBall (φ x) r) ∩ P
  let T := closedBall x ((K + 1 : ℝ) * r)
  apply measureReal_le_of_law_le ha ((hφ measurableSet_closedBall).inter hP)
    measurableSet_closedBall (div_nonneg hU hL.le)
  filter_upwards [ae_same_label (μ := μ) ha] with y hy
  by_cases hn : law μ a y S = 0
  · change (law μ a y).real S ≤ U / L * (law μ a y).real T
    rw [measureReal_def, hn, ENNReal.toReal_zero]
    exact mul_nonneg (div_nonneg hU hL.le) measureReal_nonneg
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ S, a z = a y := by
    by_contra! h
    apply hn
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hy] with z hz using fun hzs => h z hzs hz
  rw [← law_eq_of_label_eq (μ := μ) hzy]
  have hz' : dist (φ z) (φ x) ≤ r := hz.1
  have hsub : S ⊆ φ ⁻¹' closedBall (φ z) (2 * r) := by
    intro w hw
    change dist (φ w) (φ z) ≤ 2 * r
    rw [two_mul]
    exact (dist_triangle_right _ _ (φ x)).trans (add_le_add hw.1 hz')
  have ht : closedBall z r ⊆ T := by
    intro w hw
    have hzx : dist z x ≤ K * r := by
      have he := hp.dist_le_mul (φ z) (φ x)
      rw [hid z, hid x] at he
      exact he.trans (mul_le_mul_of_nonneg_left hz' K.coe_nonneg)
    change dist w x ≤ (K + 1 : ℝ) * r
    rw [add_mul, one_mul, add_comm]
    exact (dist_triangle _ z _).trans (add_le_add hw hzx)
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  exact mul_le_mul ((measureReal_mono hsub).trans (hu z hz.2))
    ((hl z hz.2).trans (measureReal_mono ht)) hL.le hU

end InvariantGraphs
