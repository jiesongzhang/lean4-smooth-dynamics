import TheoremBBridge.CountingTransfer

/-!
# Comparing ball masses with a family of sets on another probability space

A finite label on X is matched to a label on Y. For each center x, let R x
be a measurable set in Y. We require that R x contain all the labels of nearby
points and that centers whose sets overlap are close. Either condition may
hold only on a fixed measurable patch of X.

The weight is the ratio of the two label probabilities. Integrating it over
a subset of X costs at most the total probability in Y of the labels seen in
that subset. Thus the ratio needs to be subexponential only at the sampled
point. There is no simultaneous uniformity assumption on nearby points.
-/

open MeasureTheory Filter Metric Set
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.EntropyDimension
open scoped Topology ENNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {σ : Measure X} [IsProbabilityMeasure σ] {τ : Measure Y} [IsProbabilityMeasure τ]

section Label

variable {I : Type} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {p : X → I} {q : Y → I} {D : Set X} {E : Set Y}

/-- Reweight the observed label using the probability on Y. -/
noncomputable def ratio (σ : Measure X) (τ : Measure Y) (p : X → I) (q : Y → I) (x : X) :=
  τ.real (q ⁻¹' {p x}) / σ.real (p ⁻¹' {p x})

omit [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] in
theorem ratio_measurable (hp : Measurable p) :
    Measurable (ratio σ τ p q) :=
  (measurable_of_countable fun i => τ.real (q ⁻¹' {i}) / σ.real (p ⁻¹' {i})).comp hp

/-- The total weight in D is bounded by the mass of any set containing
every label represented in D. Zero-probability labels cause no problem. -/
theorem ratio_integral (hp : Measurable p) (hq : Measurable q)
    (h : ∀ z ∈ D, ∀ y, q y = p z → y ∈ E) :
    (∫⁻ z in D, ENNReal.ofReal (ratio σ τ p q z) ∂σ) ≤ τ E := by
  let J := ↥(p '' D)
  let A (i : J) := p ⁻¹' {i.val}
  let B (i : J) := q ⁻¹' {i.val}
  have hA (i : J) : MeasurableSet (A i) := hp (measurableSet_singleton _)
  have hB (i : J) : MeasurableSet (B i) := hq (measurableSet_singleton _)
  have hdA : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hx hy => hij (Subtype.ext (Eq.trans (Eq.symm hx) hy))
  have hdB : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hx hy => hij (Subtype.ext (Eq.trans (Eq.symm hx) hy))
  have hD : D ⊆ ⋃ i, A i :=
    fun z hz => mem_iUnion.mpr ⟨⟨p z, z, hz, rfl⟩, rfl⟩
  have hE : (⋃ i, B i) ⊆ E := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨z, hz, he⟩ := i.property
    exact h z hz y (Eq.trans hi he.symm)
  refine (lintegral_mono_set hD).trans (le_trans ?_ (measure_mono hE))
  rw [lintegral_iUnion hA hdA, measure_iUnion hdB hB]
  refine tsum_le_tsum fun i => ?_
  calc
    _ ≤ ∫⁻ _ in A i, τ (B i) / σ (A i) ∂σ := by
      refine setLIntegral_mono measurable_const ?_
      intro z hz
      unfold ratio
      rw [show p z = i.val from hz]
      refine (ENNReal.ofReal_div_le measureReal_nonneg).trans ?_
      rw [measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ τ (B i) := by rw [setLIntegral_const, mul_comm]; exact ENNReal.mul_div_le

end Label

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    {I : ℕ → Type} [∀ n, MeasurableSpace (I n)] [∀ n, Countable (I n)]
    [∀ n, MeasurableSingletonClass (I n)] {p : ∀ n, X → I n} {q : ∀ n, Y → I n}
    {S : Set X} {R : ℕ → X → Set Y} {r s : ℕ → ℝ} {χ d : ℝ}

/-- A family of overlapping sets recording nearby labels. The lower
inclusion is tested on labels; the upper bound concerns only shared
observations. Neither the sets nor the balls need form a partition. -/
structure Incidence (S : Set X) (p : ∀ n, X → I n) (q : ∀ n, Y → I n)
    (R : ℕ → X → Set Y) (r s : ℕ → ℝ) : Prop where
  patch : MeasurableSet S
  left : ∀ n, Measurable (p n)
  right : ∀ n, Measurable (q n)
  meas : ∀ n, MeasurableSet {t : X × Y | t.2 ∈ R n t.1}
  covers : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ z ∈ S, dist z x < r n →
    ∀ y, q n y = p n z → y ∈ R n x
  overlap : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ R n x, y ∈ R n z → dist z x < s n

omit [BorelSpace X] [SecondCountableTopology X] [∀ n, Countable (I n)]
    [∀ n, MeasurableSingletonClass (I n)] in
theorem Incidence.mass_measurable (H : Incidence S p q R r s) (n : ℕ) :
    Measurable fun x => τ.real (R n x) :=
  (measurable_measure_prodMk_left (ν := τ) (H.meas n)).ennreal_toReal

theorem Incidence.lower (H : Incidence S p q R r s) :
    ∀ᵐ x ∂σ, x ∈ S → ∀ᶠ n in atTop,
      ratio σ τ (p n) (q n) x * σ.real (ball x (r n / 2)) ≤ loss n * τ.real (R n x) := by
  refine ae_weighted (R := fun n x => ball x (r n / 2)) (W := fun n x => τ.real (R n x))
    H.patch (fun _ => measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
    (fun n => ratio_measurable (H.left n)) H.mass_measurable
    (fun _ _ => measureReal_nonneg) ?_
  filter_upwards [H.covers] with n hn
  intro x hx y hy
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ratio_integral (H.left n) (H.right n) ?_
  rintro z ⟨hz, hyz⟩
  apply hn x hx z hz
  have h₁ := mem_ball.mp hy
  have h₂ := mem_ball.mp hyz
  linarith only [h₁, h₂, dist_triangle_left z x y]

omit [∀ n, Countable (I n)] [∀ n, MeasurableSingletonClass (I n)] in
theorem Incidence.upper (H : Incidence S p q R r s) :
    ∀ᵐ x ∂σ, x ∈ S → ∀ᶠ n in atTop,
      τ.real (R n x) ≤ loss n * σ.real (ball x (s n)) := by
  have hm (n : ℕ) : Measurable fun x => σ.real (ball x (s n)) :=
    (measurable_measure_prodMk_left (ν := σ)
      (show MeasurableSet {t : X × X | dist t.2 t.1 < s n} from
        measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)).ennreal_toReal
  suffices ∀ᵐ x ∂σ, x ∈ S → ∀ᶠ n in atTop,
      1 * τ.real (R n x) ≤ loss n * σ.real (ball x (s n)) by simpa only [one_mul] using this
  refine ae_weighted (w := fun _ _ => 1) H.patch H.meas (fun _ => measurable_const) hm
    (fun _ _ => measureReal_nonneg) ?_
  filter_upwards [H.overlap] with n hn
  intro x hx y hy
  rw [setLIntegral_const, ENNReal.ofReal_one, one_mul, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact measure_mono fun z hz => hn x hx z hz.1 y hy hz.2

private theorem half_scale (hr : HasRate r (-χ)) :
    HasRate (fun n => r n / 2) (-χ) := by
  simpa only [sub_zero] using hr.div (hasRate_const (zero_lt_two : (0 : ℝ) < 2))

private theorem rate_between {u v w : ℕ → ℝ} {a : ℝ}
    (hu : HasRate u a) (hw : HasRate w a)
    (hl : ∀ᶠ n in atTop, u n ≤ v n) (hh : ∀ᶠ n in atTop, v n ≤ w n) :
    HasRate v a := by
  have hp := (hu.1.and hl).mono fun _ h => h.1.trans_le h.2
  refine ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' hu.2 hw.2 ?_ ?_⟩
  · filter_upwards [hu.1, hl] with n hn h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn h) (by positivity)
  · filter_upwards [hp, hh] with n hn h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn h) (by positivity)

/-- Transfer a local dimension in X to the mass rate of the observations in Y. -/
theorem Incidence.rate (H : Incidence S p q R r s) (hχ : 0 < χ)
    (hr : HasRate r (-χ)) (hs : HasRate s (-χ))
    (hw : ∀ᵐ x ∂σ, HasRate (fun n => ratio σ τ (p n) (q n) x) 0)
    (hd : ∀ᵐ x ∂σ, HasLocalDimension σ x d) :
    ∀ᵐ x ∂σ, x ∈ S → HasRate (fun n => τ.real (R n x)) (d * -χ) := by
  filter_upwards [H.lower (σ := σ) (τ := τ), H.upper (σ := σ) (τ := τ), hw, hd]
    with x hl hh hx hy
  intro hxS
  have hlo := (hx.mul (HasExponent.hasRate hy hχ (half_scale hr))).div loss_rate
  have hhi := loss_rate.mul (HasExponent.hasRate hy hχ hs)
  rw [zero_add, sub_zero] at hlo
  rw [zero_add] at hhi
  exact rate_between hlo hhi ((hl hxS).mono fun n h => (div_le_iff₀' (loss_pos n)).mpr h)
    (hh hxS)

/-- Conversely a rate in the reference space yields the local dimension in X. -/
theorem Incidence.dimension (H : Incidence S p q R r s) (hχ : 0 < χ)
    (hr : HasRate r (-χ)) (hs : HasRate s (-χ))
    (hw : ∀ᵐ x ∂σ, HasRate (fun n => ratio σ τ (p n) (q n) x) 0)
    (hd : ∀ᵐ x ∂σ, x ∈ S → HasRate (fun n => τ.real (R n x)) (d * -χ)) :
    ∀ᵐ x ∂σ, x ∈ S → HasLocalDimension σ x d := by
  filter_upwards [H.lower (σ := σ) (τ := τ), H.upper (σ := σ) (τ := τ), hw, hd]
    with x hl hh hx hy
  intro hxS
  have hlo := (hy hxS).div loss_rate
  have hhi := (loss_rate.mul (hy hxS)).div hx
  rw [sub_zero, mul_neg] at hlo
  rw [zero_add, sub_zero, mul_neg] at hhi
  suffices HasLocalDimension σ x (d * χ / χ) by rwa [mul_div_cancel_right₀ _ hχ.ne'] at this
  refine exponent_of_bounds (u := fun t => σ.real (ball x t))
    (fun _ _ hle => measureReal_mono (ball_subset_ball hle)) hχ (half_scale hr) hs hlo hhi
    ((hh hxS).mono fun n h => (div_le_iff₀' (loss_pos n)).mpr h) ?_
  filter_upwards [hx.1, hl hxS] with n hn h using (le_div_iff₀' hn).mpr h

end InvariantGraphs.TwoSided.Counting
