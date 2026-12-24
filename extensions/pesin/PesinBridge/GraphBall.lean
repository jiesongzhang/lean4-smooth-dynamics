module

public import PesinBridge.GraphBallComparison
public import PesinBridge.GraphBallDistribution
public import SmoothDynamics.GraphDimension
public import SmoothDynamics.TransverseDimension

/-!
# A one-sided dimension comparison for a measurable graph

Given a Lipschitz left inverse, a lower bound for the local dimension of
the base measure, an upper bound for the dimension along a label, and a
lower bound for the graph dimension along that label, we obtain a lower
Hausdorff dimension bound for the whole graph measure. The proof only uses
countably many scales and does not require a Besicovitch covering property.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Metric Topology
open scoped ENNReal NNReal MeasureTheory
open SmoothDynamics.ConditionalPlaques SmoothDynamics.GraphDimension
open SmoothDynamics.TransverseDimension SmoothDynamics.LocalDimension

namespace InvariantGraphs

private theorem scale_tendsto_zero {C : ℝ} (hC : 0 < C) :
    Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
      tendsto_id'.mpr nhdsWithin_le_nhds).const_mul C
  · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hC hr

variable {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [mZ : MeasurableSpace Z] {μ : Measure X} [IsFiniteMeasure μ]
  {φ : X → Y} {p : Y → X} {a : X → Z} {K : ℝ≥0} {d k s : ℝ}

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The conditional mass of a graph ball varies measurably with the center. -/
theorem measurable_law_graph_closedBall (hφ : Measurable φ) (ha : Measurable a) (r : ℝ) :
    Measurable fun x => law μ a x (φ ⁻¹' closedBall (φ x) r) := by
  let κ := (condExpKernel μ (mZ.comap a)).comap id (measurable_id'' ha.comap_le)
  exact Kernel.measurable_kernel_prodMk_left (κ := κ)
    (t := {p : X × X | dist (φ p.2) (φ p.1) ≤ r})
    (measurableSet_le ((hφ.comp measurable_snd).dist (hφ.comp measurable_fst)) measurable_const)

variable [MeasurableEq Z]

/-- A conditional ball estimate for graph measures. All three small-radius
thresholds may vary with the center. -/
theorem lowerHD_graph_of_conditional_balls (hφ : Measurable φ) (hp : LipschitzWith K p)
    (hid : Function.LeftInverse p φ) (ha : Measurable a)
    (hd : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (closedBall x r) ≤ r ^ d)
    (hk : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ k ≤ (law μ a x).real (closedBall x r))
    (hs : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (law μ a x).real (φ ⁻¹' closedBall (φ x) r) ≤ r ^ s) :
    ENNReal.ofReal (d + s - k) ≤ lowerHD (μ.map φ) := by
  let B : ℝ := K + 1
  have hB : 0 < B := by unfold B; positivity
  let A := fun r : ℝ => {x | μ.real (closedBall x (B * r)) ≤ (B * r) ^ d ∧
    r ^ k ≤ (law μ a x).real (closedBall x r) ∧
    (law μ a x).real (φ ⁻¹' closedBall (φ x) (2 * r)) ≤ (2 * r) ^ s}
  have hA (r : ℝ) : MeasurableSet (A r) := by
    have hm : Measurable fun x => μ (closedBall x (B * r)) :=
      measurable_measure_prodMk_left (ν := μ) (s := {p : X × X | dist p.2 p.1 ≤ B * r})
        (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
    exact (measurableSet_le hm.ennreal_toReal measurable_const).inter
      ((measurableSet_le measurable_const (measurable_law_closedBall ha r).ennreal_toReal).inter
      (measurableSet_le (measurable_law_graph_closedBall hφ ha (2 * r)).ennreal_toReal
        measurable_const))
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let P := fun n : ℕ => {x | ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < ε n → x ∈ A q}
  have hP (n : ℕ) : MeasurableSet (P n) := by
    simp only [P, ofPred_forall]
    exact .iInter fun q => .iInter fun _ => .iInter fun _ => hA q
  have hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ P n := by
    filter_upwards [hd, hk, hs] with x hxd hxk hxs
    have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), x ∈ A r :=
      ((scale_tendsto_zero hB).eventually hxd).and
        (hxk.and ((scale_tendsto_zero zero_lt_two).eventually hxs))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨n, fun q hq hq' => hsub ⟨?_, hq⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq]
    exact hq'.trans hn
  refine le_iInf fun E => le_iInf fun hE => le_iInf fun he => ?_
  rw [Measure.map_apply hφ hE] at he
  have hmass : μ (φ ⁻¹' E) ≤ μ (⋃ n, (φ ⁻¹' E) ∩ P n) := by
    apply measure_mono_ae
    filter_upwards [hcov] with x hx
    obtain ⟨n, hn⟩ := hx
    exact fun hxE => mem_iUnion_of_mem n ⟨hxE, hn⟩
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null (he.trans_le hmass).ne'
  apply le_dimH_of_block_ball_bound hφ (hP n)
    (C := (2 : ℝ) ^ s * B ^ d) (ε := ε n) (by positivity) (by unfold ε; positivity) _ hn
  intro x hx q hq hq'
  have h := graph_ball_mass_le hφ hp hid ha (hP n) (x := x) (r := (q : ℝ))
    (L := (q : ℝ) ^ k) (U := (2 * (q : ℝ)) ^ s) (by positivity) (by positivity)
    (fun z hz => (hz q hq hq').2.1) (fun z hz => (hz q hq hq').2.2)
  refine (h.trans (mul_le_mul_of_nonneg_left (hx q hq hq').1 (by positivity))).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq.le, Real.mul_rpow hB.le hq.le,
    Real.rpow_sub hq, Real.rpow_add hq]
  ring

/-- A one-sided lower dimension gives all weaker upper mass bounds. -/
theorem eventually_le_rpow_of_lowerExponent {u : ℝ → ℝ} (hu : LowerExponent u d)
    {q : ℝ} (hq : q < d) : ∀ᶠ r in 𝓝[>] (0 : ℝ), u r ≤ r ^ q := by
  filter_upwards [hu.1, hu.2 q hq, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hpos hlog hr hr'
  have hr0 : 0 < r := hr
  rw [← Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hr0 q), Real.log_rpow hr0]
  exact (le_div_iff_of_neg (Real.log_neg hr0 hr')).mp hlog

/-- Exact dimension supplies the lower mass bound used for the base conditional law. -/
theorem eventually_rpow_le_of_hasExponent {u : ℝ → ℝ} (hu : HasExponent u k)
    {q : ℝ} (hq : k < q) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ q ≤ u r := by
  filter_upwards [hu.1, hu.2.eventually_lt_const hq, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hpos hlog hr hr'
  have hr0 : 0 < r := hr
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hr0 q) hpos, Real.log_rpow hr0]
  exact (div_le_iff_of_neg (Real.log_neg hr0 hr')).mp hlog.le

/-- The graph gains at least the conditional dimension excess. Only lower
dimensions of the base and of the conditional graph are used, while the
base conditional needs only an upper dimension estimate. -/
theorem lowerHD_graph_of_conditional_exponents (hφ : Measurable φ) (hp : LipschitzWith K p)
    (hid : Function.LeftInverse p φ) (ha : Measurable a)
    (hd : ∀ᵐ x ∂μ, LowerExponent (fun r => μ.real (closedBall x r)) d)
    (hk : ∀ q > k, ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ q ≤ (law μ a x).real (closedBall x r))
    (hs : ∀ᵐ x ∂μ, LowerExponent (fun r =>
      (law μ a x).real (φ ⁻¹' closedBall (φ x) r)) s) :
    ENNReal.ofReal (d + s - k) ≤ lowerHD (μ.map φ) := by
  have ht : Tendsto (fun ε : ℝ => d - ε + (s - ε) - (k + ε))
      (𝓝[>] 0) (𝓝 (d + s - k)) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (((tendsto_const_nhds (x := d)).sub h).add
      ((tendsto_const_nhds (x := s)).sub h)).sub ((tendsto_const_nhds (x := k)).add h)
  apply le_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  exact lowerHD_graph_of_conditional_balls hφ hp hid ha
    (hd.mono fun _ hx => eventually_le_rpow_of_lowerExponent hx (sub_lt_self _ hε'))
    (hk _ (lt_add_of_pos_right _ hε'))
    (hs.mono fun _ hx => eventually_le_rpow_of_lowerExponent hx (sub_lt_self _ hε'))

/-- Specialization when the label has exact conditional dimension on the base. -/
theorem lowerHD_graph_of_exact_conditional_exponent (hφ : Measurable φ) (hp : LipschitzWith K p)
    (hid : Function.LeftInverse p φ) (ha : Measurable a)
    (hd : ∀ᵐ x ∂μ, LowerExponent (fun r => μ.real (closedBall x r)) d)
    (hk : ∀ᵐ x ∂μ, HasExponent (fun r => (law μ a x).real (closedBall x r)) k)
    (hs : ∀ᵐ x ∂μ, LowerExponent (fun r =>
      (law μ a x).real (φ ⁻¹' closedBall (φ x) r)) s) :
    ENNReal.ofReal (d + s - k) ≤ lowerHD (μ.map φ) :=
  lowerHD_graph_of_conditional_exponents hφ hp hid ha hd
    (fun _ hq => hk.mono fun _ hx => eventually_rpow_le_of_hasExponent hx hq) hs

end InvariantGraphs
