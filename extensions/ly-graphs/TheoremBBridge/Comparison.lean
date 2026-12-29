module

public import InvariantGraphs.Comparison

@[expose] public section

/-! # Conditional ball comparisons for a factor map

The disintegration is the independent Ledrappier–Young library's
`InvariantGraphs.ConditionalLaw`.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal

namespace InvariantGraphs

section Disintegration

variable {X : Type*} [MeasurableSpace X]

variable {μ : Measure X} [IsFiniteMeasure μ] {σ : X → Measure X}

theorem ConditionalLaw.int (D : ConditionalLaw μ σ) {A : Set X} (hA : MeasurableSet A) :
    Integrable (fun x => (σ x).real A) μ := by
  apply integrable_toReal_of_lintegral_ne_top (D.measurable A hA).aemeasurable
  rw [D.total A hA]
  exact measure_ne_top _ _

omit [IsFiniteMeasure μ] in
theorem ConditionalLaw.avg (D : ConditionalLaw μ σ) {A : Set X} (hA : MeasurableSet A) :
    (∫ x, (σ x).real A ∂μ) = μ.real A := by
  have hf : ∀ᵐ x ∂μ, σ x A < ∞ := ae_of_all _ fun x => by
    let := D.finite x
    exact measure_lt_top _ _
  exact (integral_toReal (D.measurable A hA).aemeasurable hf).trans
    (congrArg ENNReal.toReal (D.total A hA))

/-- Inequality (3.5) before the smooth-volume bound. -/
theorem ConditionalLaw.transverse (D : ConditionalLaw μ σ) {A : Set X} (hA : MeasurableSet A)
    (c : ℝ) : c * μ.real {x | c ≤ (σ x).real A} ≤ μ.real A := by
  let U := {x | c ≤ (σ x).real A}
  have hU : MeasurableSet U := measurableSet_le measurable_const (D.measurable A hA).ennreal_toReal
  calc
    _ = ∫ x, U.indicator (fun _ => c) x ∂μ := by
      rw [integral_indicator_const c hU, smul_eq_mul, mul_comm]
    _ ≤ ∫ x, (σ x).real A ∂μ := by
      refine integral_mono ((integrable_const _).indicator hU) (D.int hA) ?_
      intro x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact hx
      · rw [indicator_of_notMem hx]
        exact measureReal_nonneg
    _ = _ := D.avg hA

theorem ConditionalLaw.transfer (D : ConditionalLaw μ σ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (t : ℝ)
    (hle : ∀ᵐ x ∂μ, (σ x).real A ≤ t * (σ x).real B) :
    μ.real A ≤ t * μ.real B := by
  rw [← D.avg hA, ← D.avg hB, ← integral_const_mul]
  exact integral_mono_ae (D.int hA) ((D.int hB).const_mul t) hle

theorem sample_atom {x : X} {A : Set X}
    (hc : ∀ᵐ y ∂σ x, σ y = σ x) (hA : (σ x).real A ≠ 0) :
    ∃ y ∈ A, σ y = σ x := by
  by_contra hn
  have hsub : A ⊆ {y | ¬σ y = σ x} := fun y hy he => hn ⟨y, hy, he⟩
  have hzero := measure_mono_null hsub (ae_iff.mp hc)
  exact hA (by simp [Measure.real, hzero])

end Disintegration

section Ball

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  [MeasurableSpace M] [MeasurableSpace N]
  {m : Measure M} {ν : Measure N}
  {π : N → M} {L : ℝ≥0} {σ : N → Measure N} {τ : M → Measure M}
  {p : N → ℝ}

/-- On the observed base label the base conditional law is fixed. A lower
bound for the mass of this label suffices. -/
def LabelBound (π : N → M) (σ : N → Measure N) (τ : M → Measure M)
    (p : N → ℝ) : Prop :=
  ∀ z, p z ≤ (σ z).real {w | τ (π w) = τ (π z)}

/-- The estimates (3.4), with u = δUp - ε and v = δBase + ε. -/
def OnBlock (π : N → M) (σ : N → Measure N) (τ : M → Measure M)
    (p : N → ℝ) (G : Set N) (K r₀ u v : ℝ) : Prop :=
  ∀ z ∈ G, 1 ≤ K * p z ∧ ∀ r : ℝ, 0 < r → r < r₀ →
    (σ z).real (ball z r) ≤ r ^ u ∧ r ^ v ≤ (τ (π z)).real (ball (π z) r)

/-- Single-atom comparison in Lemma 3.2. -/
theorem atom_bound (up : ConditionalLaw ν σ) (base : ConditionalLaw m τ)
    (hπ : LipschitzWith L π) (hp : LabelBound π σ τ p)
    {G : Set N} {K r₀ u v : ℝ} (hK : 0 < K) (hG : OnBlock π σ τ p G K r₀ u v)
    (w : N) (r : ℝ) (hr : 0 < r) (hr' : 2 * r < r₀) :
    ∀ᵐ x ∂ν, (σ x).real (ball w r ∩ G) ≤
      K * (2 * r) ^ u * (σ x).real
        (π ⁻¹' {y | r ^ v ≤ (τ y).real (ball (π w) ((1 + L.val) * r))}) := by
  filter_upwards [up.own] with x hx
  let B' := ball (π w) ((1 + L.val) * r)
  let U := {y | r ^ v ≤ (τ y).real B'}
  by_cases hz : (σ x).real (ball w r ∩ G) = 0
  · rw [hz]
    exact mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (by positivity) _)) measureReal_nonneg
  obtain ⟨z, ⟨hzw, hzg⟩, he⟩ := sample_atom hx hz
  rw [← he]
  let := up.finite z
  let := base.finite (π z)
  have hd : dist z w < r := mem_ball.mp hzw
  have hsmall : ball w r ∩ G ⊆ ball z (2 * r) := by
    refine inter_subset_left.trans (ball_subset_ball' ?_)
    rw [dist_comm w z]
    linarith
  have hbig : ball (π z) r ⊆ B' := by
    refine ball_subset_ball' ?_
    have h := (hπ.dist_le_mul z w).trans (mul_le_mul_of_nonneg_left hd.le L.property)
    change dist (π z) (π w) ≤ L.val * r at h
    linarith
  have hπz : r ^ v ≤ (τ (π z)).real B' :=
    ((hG z hzg).2 r hr (by linarith)).2.trans (measureReal_mono hbig)
  have hsub : {y | τ (π y) = τ (π z)} ⊆ π ⁻¹' U := by
    intro y hy
    change τ (π y) = τ (π z) at hy
    change r ^ v ≤ (τ (π y)).real B'
    rwa [hy]
  have hweight : 1 ≤ K * (σ z).real (π ⁻¹' U) :=
    (hG z hzg).1.trans (mul_le_mul_of_nonneg_left ((hp z).trans (measureReal_mono hsub)) hK.le)
  calc
    _ ≤ (2 * r) ^ u := (measureReal_mono hsmall).trans ((hG z hzg).2 _ (by positivity) hr').1
    _ ≤ (2 * r) ^ u * (K * (σ z).real (π ⁻¹' U)) :=
      le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _) hweight
    _ = _ := by dsimp [U, B']; ring

variable [BorelSpace M] [BorelSpace N] [IsFiniteMeasure m] [IsFiniteMeasure ν]

/-- The estimate only needs control of the base measure at one projected
center and one radius. This form allows a point-dependent cutoff. -/
theorem block_bound_at (up : ConditionalLaw ν σ) (base : ConditionalLaw m τ)
    (hπ : LipschitzWith L π) (hmap : ν.map π = m) (hp : LabelBound π σ τ p)
    {d C : ℝ}
    {G : Set N} (hmG : MeasurableSet G)
    {K r₀ u v : ℝ} (hK : 0 < K) (hG : OnBlock π σ τ p G K r₀ u v)
    (w : N) (r : ℝ) (hr : 0 < r) (hr' : r < r₀ / 2)
    (hvol : m.real (ball (π w) ((1 + L.val) * r)) ≤ C * ((1 + L.val) * r) ^ d) :
    (ν.restrict G).real (ball w r) ≤
      (K * 2 ^ u * (C * (1 + L.val) ^ d)) * r ^ (d + u - v) := by
  let B' := ball (π w) ((1 + L.val) * r)
  let U := {y | r ^ v ≤ (τ y).real B'}
  have hB' : MeasurableSet B' := measurableSet_ball
  have hU : MeasurableSet U := measurableSet_le measurable_const
    (base.measurable B' hB').ennreal_toReal
  have hL : 0 ≤ L.val := L.property
  have hmass : r ^ v * m.real U ≤ C * ((1 + L.val) * r) ^ d :=
    (base.transverse hB' _).trans hvol
  have hμ : m.real U ≤ C * (1 + L.val) ^ d * r ^ (d - v) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hr v)
    rw [Real.mul_rpow (show 0 ≤ 1 + L.val by positivity) hr.le] at hmass
    calc
      _ ≤ _ := hmass
      _ = _ := by
        rw [Real.rpow_sub hr]
        have hne := (Real.rpow_pos_of_pos hr v).ne'
        field_simp
  have hpre : ν.real (π ⁻¹' U) = m.real U := by
    rw [← map_measureReal_apply hπ.continuous.measurable hU, hmap]
  rw [measureReal_restrict_apply measurableSet_ball]
  calc
    _ ≤ K * (2 * r) ^ u * ν.real (π ⁻¹' U) :=
      up.transfer (measurableSet_ball.inter hmG) (hU.preimage hπ.continuous.measurable) _
        (atom_bound up base hπ hp hK hG w r hr (by linarith))
    _ ≤ K * (2 * r) ^ u * (C * (1 + L.val) ^ d * r ^ (d - v)) := by
      rw [hpre]
      exact mul_le_mul_of_nonneg_left hμ (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
        show d + u - v = u + (d - v) by ring, Real.rpow_add hr]
      ring

/-- Uniform ball bound for the restriction of the graph measure to one good block. -/
theorem block_bound (up : ConditionalLaw ν σ) (base : ConditionalLaw m τ)
    (hπ : LipschitzWith L π) (hmap : ν.map π = m) (hp : LabelBound π σ τ p)
    {d C : ℝ} (hvol : ∀ x : M, ∀ r : ℝ, 0 < r → m.real (ball x r) ≤ C * r ^ d)
    {G : Set N} (hmG : MeasurableSet G)
    {K r₀ u v : ℝ} (hK : 0 < K) (hG : OnBlock π σ τ p G K r₀ u v)
    (w : N) (r : ℝ) (hr : 0 < r) (hr' : r < r₀ / 2) :
    (ν.restrict G).real (ball w r) ≤
      (K * 2 ^ u * (C * (1 + L.val) ^ d)) * r ^ (d + u - v) :=
  block_bound_at up base hπ hmap hp hmG hK hG w r hr hr'
    (hvol (π w) ((1 + L.val) * r) (by have := L.property; positivity))

end Ball
end InvariantGraphs
