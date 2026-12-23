module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

/-!
# Uniform bounds for conditional ball masses

This file proves the countable exhaustion in (3.4) of Lemma 3.2.
The local dimension limits are inputs. Only the masses at fixed rational
radii have to be measurable. The two real exponents can have either sign.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace InvariantGraphs

/-- Pointwise inputs to the uniformization step. The conditional measures
upstairs and downstairs are denoted by `σ z` and `τ (π z)`, respectively. -/
structure LocalData {M N : Type*} [MetricSpace M] [MetricSpace N]
    [MeasurableSpace M] [MeasurableSpace N]
    (ν : Measure N) (π : N → M) (σ : N → Measure N) (τ : M → Measure M)
    (p : N → ℝ) (δu δb : ℝ) : Prop where
  σ_finite : ∀ z, IsFiniteMeasure (σ z)
  τ_finite : ∀ x, IsFiniteMeasure (τ x)
  p_measurable : Measurable p
  σ_measurable : ∀ q : ℚ, Measurable (fun z => (σ z).real (Metric.ball z (q : ℝ)))
  τ_measurable : ∀ q : ℚ,
    Measurable (fun z => (τ (π z)).real (Metric.ball (π z) (q : ℝ)))
  mass_pos : ∀ᵐ z ∂ν, ∀ᶠ r : ℝ in 𝓝[>] 0,
    0 < (σ z).real (Metric.ball z r) ∧ 0 < (τ (π z)).real (Metric.ball (π z) r)
  dim_up : ∀ᵐ z ∂ν, Tendsto
    (fun r : ℝ => Real.log ((σ z).real (Metric.ball z r)) / Real.log r)
    (𝓝[>] 0) (𝓝 δu)
  dim_base : ∀ᵐ z ∂ν, Tendsto
    (fun r : ℝ => Real.log ((τ (π z)).real (Metric.ball (π z) r)) / Real.log r)
    (𝓝[>] 0) (𝓝 δb)

/-- Multiplication by `log r` reverses the inequalities when `0 < r < 1`. -/
private theorem eventually_power_bounds {A B : ℝ → ℝ} {a b ε : ℝ}
    (hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < A r ∧ 0 < B r)
    (ha : Tendsto (fun r => Real.log (A r) / Real.log r) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun r => Real.log (B r) / Real.log r) (𝓝[>] 0) (𝓝 b))
    (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, A r ≤ r ^ (a - ε) ∧ r ^ (b + ε) ≤ B r := by
  filter_upwards [hp, ha.eventually_const_lt (sub_lt_self a hε),
    hb.eventually_lt_const (lt_add_of_pos_right b hε),
    Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr hA hB hr'
  have hlog := Real.log_neg hr'.1 hr'.2
  constructor
  · apply (Real.log_le_log_iff hr.1 (Real.rpow_pos_of_pos hr'.1 _)).mp
    rw [Real.log_rpow hr'.1]
    exact ((lt_div_iff_of_neg hlog).mp hA).le
  · apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hr'.1 _) hr.2).mp
    rw [Real.log_rpow hr'.1]
    exact ((div_lt_iff_of_neg hlog).mp hB).le

/-- Approach a radius from above for the upper bound, and from below
for the lower bound. Monotonicity of ball mass suffices, so no assumption
on the mass of spheres is needed. -/
private theorem extend_rational_bounds {A B : ℝ → ℝ} {a b R : ℝ}
    (hA : Monotone A) (hB : Monotone B)
    (h : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < R →
      A q ≤ (q : ℝ) ^ a ∧ (q : ℝ) ^ b ≤ B q)
    (r : ℝ) (hr : 0 < r) (hr' : r < R) :
    A r ≤ r ^ a ∧ r ^ b ≤ B r := by
  constructor
  · apply le_of_not_gt
    intro hbad
    have he : ∀ᶠ t in 𝓝[>] r, t ^ a < A r :=
      ((Real.continuousAt_rpow_const r a (.inl hr.ne')).tendsto.eventually_lt_const
        hbad).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hs'⟩ := (nhdsGT_basis r).eventually_iff.mp he
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min hs hr')
    obtain ⟨hqs, hqR⟩ := lt_min_iff.mp hq'
    exact (hs' ⟨hq, hqs⟩).not_ge ((hA hq.le).trans (h q (hr.trans hq) hqR).1)
  · apply le_of_not_gt
    intro hbad
    have he : ∀ᶠ t in 𝓝[<] r, B r < t ^ b :=
      ((Real.continuousAt_rpow_const r b (.inl hr.ne')).tendsto.eventually_const_lt
        hbad).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hs'⟩ := (nhdsLT_basis r).eventually_iff.mp he
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (max_lt hs hr)
    obtain ⟨hsq, hq0⟩ := max_lt_iff.mp hq
    exact (hs' ⟨hsq, hq'⟩).not_ge ((h q hq0 (hq'.trans hr')).2.trans (hB hq'.le))

/-- Equation (3.4) on a countable measurable cover modulo a null set.
On block `n` one may take `K = n + 1` and `r₀ = 1 / K`. -/
theorem LocalData.blocks {M N : Type*} [MetricSpace M] [MetricSpace N]
    [MeasurableSpace M] [MeasurableSpace N]
    {ν : Measure N} {π : N → M} {σ : N → Measure N} {τ : M → Measure M}
    {p : N → ℝ} {δu δb : ℝ}
    (D : LocalData ν π σ τ p δu δb) (hobs : ∀ᵐ z ∂ν, 0 < p z) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : ℕ → Set N, (∀ n, MeasurableSet (G n)) ∧
      (∀ᵐ z ∂ν, ∃ n, z ∈ G n) ∧
      ∀ n, ∃ K r₀ : ℝ, 0 < K ∧ 0 < r₀ ∧
        ∀ z ∈ G n, 1 ≤ K * p z ∧ ∀ r : ℝ, 0 < r → r < r₀ →
          (σ z).real (Metric.ball z r) ≤ r ^ (δu - ε) ∧
          r ^ (δb + ε) ≤ (τ (π z)).real (Metric.ball (π z) r) := by
  let R (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let A (z : N) (r : ℝ) := (σ z).real (Metric.ball z r)
  let B (z : N) (r : ℝ) := (τ (π z)).real (Metric.ball (π z) r)
  let G (n : ℕ) : Set N := {z | R n ≤ p z} ∩
    ⋂ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < R n},
      {z | A z q.val ≤ (q.val : ℝ) ^ (δu - ε)} ∩
      {z | (q.val : ℝ) ^ (δb + ε) ≤ B z q.val}
  refine ⟨G, ?_, ?_, ?_⟩
  · intro n
    refine (measurableSet_le measurable_const D.p_measurable).inter ?_
    refine MeasurableSet.iInter fun q => ?_
    exact (measurableSet_le (D.σ_measurable q.val) measurable_const).inter
      (measurableSet_le measurable_const (D.τ_measurable q.val))
  · filter_upwards [hobs, D.mass_pos, D.dim_up, D.dim_base] with z hp hm hu hb
    have he := eventually_power_bounds (A := A z) (B := B z) hm hu hb hε
    obtain ⟨s, hs, hs'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp he
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hp hs)
    obtain ⟨hnp, hns⟩ := lt_min_iff.mp hn
    refine ⟨n, hnp.le, mem_iInter.mpr fun q => ?_⟩
    exact hs' ⟨q.property.1, q.property.2.trans hns⟩
  · intro n
    have hK : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
    refine ⟨n + 1, R n, hK, one_div_pos.mpr hK, ?_⟩
    intro z hz
    refine ⟨(div_le_iff₀' hK).mp hz.1, ?_⟩
    have := D.σ_finite z
    have := D.τ_finite (π z)
    apply extend_rational_bounds (A := A z) (B := B z)
    · exact fun _ _ h => measureReal_mono (Metric.ball_subset_ball h)
    · exact fun _ _ h => measureReal_mono (Metric.ball_subset_ball h)
    · intro q hq hq'
      exact mem_iInter.mp hz.2 ⟨q, hq, hq'⟩

end InvariantGraphs
