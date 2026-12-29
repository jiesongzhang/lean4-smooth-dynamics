import TheoremBBridge.RelativeLocalRadii

/-!
# From positive patches to almost every centre

A fixed countable family of test radii and constants is enough to make
the exceptional set measurable. No regularity of its boundary is needed.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ Y} {π : Y → X} {K χ d e : ℝ} {L : ℝ≥0} {S : Set Y}
    {D E : Label X} {p q : Block Y} {P Q C : ℕ → Block Y}



theorem relative_upper_cover (hπ : Measurable π) (he : e < d)
    (h : ∀ S : Set Y, MeasurableSet S → 0 < ν S →
      ∃ V ⊆ S, MeasurableSet V ∧ 0 < ν V ∧ ∀ᵐ y ∂ν, y ∈ V →
      ∃ K > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ν.real (ball y r) ≤ μ.real (ball (π y) (K*r)) * r ^ d) :
    ∀ᵐ y ∂ν, ∃ K > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ν.real (ball y r) ≤ μ.real (ball (π y) (K*r)) * r ^ e := by
  let t := scale (-1)
  let A (k n : ℕ) := {y | ν.real (ball y (t n)) ≤
    μ.real (ball (π y) (((k:ℝ)+1)*t n)) * scale (d * -1) n}
  have hm (k n : ℕ) : MeasurableSet (A k n) := by
    refine measurableSet_le ?_ (Measurable.mul_const ?_ _)
    · exact (measurable_measure_prodMk_left (ν := ν)
        (show MeasurableSet {z : Y × Y | dist z.2 z.1 < t n} from
          measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)).ennreal_toReal
    exact (measurable_measure_prodMk_left (ν := μ)
      (show MeasurableSet {z : Y × X | dist z.2 (π z.1) < ((k:ℝ)+1)*t n} from
        measurableSet_lt (measurable_snd.dist (hπ.comp measurable_fst))
          measurable_const)).ennreal_toReal
  let D := ⋃ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, A k n
  have hD : MeasurableSet D :=
    .iUnion fun _ => .iUnion fun _ => .iInter fun _ => .iInter fun _ => hm _ _
  have hs : ∀ᵐ y ∂ν, y ∈ D := by
    rw [ae_iff]
    change ν Dᶜ = 0
    by_contra! hpos
    obtain ⟨V,hV,hV',hv,hb⟩ := h _ hD.compl (pos_iff_ne_zero.mpr hpos)
    obtain ⟨y,hy,hy'⟩ := ((frequently_ae_mem_iff.mpr hv.ne').and_eventually hb).exists
    obtain ⟨K,hK,hk⟩ := hy' hy
    obtain ⟨k,hk'⟩ := exists_nat_gt K
    have ht : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(scale_rate _).tendsto_zero (neg_lt_zero.mpr zero_lt_one),
        .of_forall fun n => scale_pos _ n⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually hk)
    refine hV hy (mem_iUnion₂.mpr ⟨k,N,mem_iInter₂.mpr ?_⟩)
    intro n hn
    have hn' : (t n) ^ d = scale (d * -1) n := by
      rw [Real.rpow_def_of_pos (scale_pos _ _),scale,Real.log_exp,scale]
      congr 1
      ring
    have hpos' : 0 < t n := scale_pos _ _
    have he' : K * t n ≤ ((k:ℝ)+1) * t n :=
      mul_le_mul_of_nonneg_right (hk'.trans (lt_add_one _)).le hpos'.le
    exact (hN n hn).trans (mul_le_mul (measureReal_mono (ball_subset_ball he')) hn'.le
      (Real.rpow_nonneg hpos'.le _) measureReal_nonneg)
  filter_upwards [hs] with y hy
  obtain ⟨k,N,hN⟩ := mem_iUnion₂.mp hy
  refine relative_upper_radii (c := 1) (t := (k:ℝ)+1) zero_lt_one (by positivity)
    zero_lt_one he ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [one_mul]
  exact mem_iInter₂.mp hN n hn

end InvariantGraphs.TwoSided.Counting
