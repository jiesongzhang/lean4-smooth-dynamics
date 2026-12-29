module

public import PesinBridge.DArcLength
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic.Positivity

/-!
# Almost everywhere subexponential growth from linear length bounds

Markov's inequality applied with threshold exp(q n) gives a summable
sequence of exceptional measures. Borel–Cantelli and a countable
intersection give a single good set for every strictly positive rate.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal

namespace InvariantGraphs.CenterArc

section General

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : ℕ → X → ℝ} {A B q : ℝ}

/-- No independence or dynamical assumptions enter this estimate. -/
theorem ae_exp_bound (hint : ∀ n, Integrable (w n) μ)
    (hpos : ∀ n, 0 ≤ᵐ[μ] w n) (hbound : ∀ n : ℕ, (∫ x, w n x ∂μ) ≤ A + B * n)
    (hq : 0 < q) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, w n x < exp (q * n) := by
  have hq' : ‖exp (-q)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
    exact neg_neg_of_pos hq
  have hsum : Summable (fun n : ℕ => (A + B * n) * exp (-q) ^ n) := by
    have hs := (summable_geometric_of_norm_lt_one hq').mul_left A
    have ht := (summable_pow_mul_geometric_of_norm_lt_one 1 hq').mul_left B
    simpa only [Pi.add_apply,pow_one,add_mul,mul_assoc] using hs.add ht
  let S (n : ℕ) := {x | exp (q * n) ≤ w n x}
  have hmeas (n : ℕ) : μ (S n) ≤ ENNReal.ofReal ((A + B * n) * exp (-q) ^ n) := by
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    rw [exp_neg,inv_pow,← div_eq_mul_inv,le_div_iff₀' (pow_pos (exp_pos _) n),
      ← exp_nat_mul,mul_comm (n:ℝ)]
    exact (mul_meas_ge_le_integral_of_nonneg (hpos n) (hint n) (exp (q*n))).trans (hbound n)
  have hs : (∑' n, μ (S n)) ≠ ∞ :=
    ((tsum_le_tsum (f := fun n => μ (S n))
      (g := fun n : ℕ => ENNReal.ofReal ((A + B * n) * exp (-q) ^ n)) hmeas).trans_lt
        hsum.tsum_ofReal_lt_top).ne
  filter_upwards [ae_eventually_notMem hs] with x hx
  exact hx.mono fun n hn => lt_of_not_ge hn

theorem ae_subexp (hint : ∀ n, Integrable (w n) μ)
    (hpos : ∀ n, 0 ≤ᵐ[μ] w n) (hbound : ∀ n : ℕ, (∫ x, w n x ∂μ) ≤ A + B * n) :
    ∀ᵐ x ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, w n x < exp (ε * n) := by
  have hQ (q : {q : ℚ // 0 < (q : ℝ)}) := ae_exp_bound hint hpos hbound q.property
  filter_upwards [ae_all_iff.mpr hQ] with x hx ε hε
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hε
  filter_upwards [hx ⟨q,hq⟩] with n hn
  exact hn.trans_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq'.le (Nat.cast_nonneg n)))

end General

/-- The sign test only needs a liminf bounded away from zero, here
applied to a putative positive limit. -/
theorem no_positive_rate {w : ℕ → ℝ} (hpos : ∀ n, 0 < w n)
    (h : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, w n < exp (ε * n)) :
    ¬ ∃ c > (0 : ℝ), Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * log (w n)) atTop (𝓝 c) := by
  rintro ⟨c,hc,ht⟩
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((h _ (half_pos hc)).and (ht.eventually_const_lt (half_lt_self hc)))).exists
  have h₃ := log_lt_log (hpos n) h₁
  rw [log_exp,mul_comm] at h₃
  exact h₃.not_ge ((lt_inv_mul_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp h₂).le

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → V} {γ : ℝ → V} {z : V →L[ℝ] ℝ} {D K l r : ℝ}

/-- The estimate on growth holds for almost every parameter, even
when the original arc is not parametrized by arclength. -/
theorem ae_velocity_subexp (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 γ)
    (hlr : l ≤ r) (hD : ∀ x, |z (F x) - z x| ≤ D) (hK : 0 ≤ K)
    (h0 : ∀ n t, t ∈ Icc l r → z (velocity F γ n t) ≠ 0)
    (hcone : ∀ n t, t ∈ Icc l r → ‖velocity F γ n t‖ ≤ K * |z (velocity F γ n t)|) :
    ∀ᵐ t ∂volume.restrict (Icc l r), ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ‖velocity F γ n t‖ < exp (ε * n) := by
  apply ae_subexp (w := fun n t => ‖velocity F γ n t‖)
    (A := K * |z (γ r) - z (γ l)|) (B := K * (2*D))
  · exact fun n => (continuous_velocity hf hg n).norm.continuousOn.integrableOn_Icc
  · exact fun _ => ae_of_all _ fun _ => norm_nonneg _
  · intro n
    exact (length_bound hf hg hlr hD hK h0 hcone n).trans_eq (by ring)

/-- Arclength on the parameter interval, counting multiplicity. -/
noncomputable def arcLengthMeasure (γ : ℝ → V) (l r : ℝ) : Measure ℝ :=
  (volume.restrict (Icc l r)).withDensity (fun t => ENNReal.ofReal ‖deriv γ t‖)

/-- Null sets for the parameter remain null for arclength. -/
theorem arcLengthMeasure_ac : arcLengthMeasure γ l r ≪ volume.restrict (Icc l r) :=
  withDensity_absolutelyContinuous _ _

/-- The set of points with a positive tangent Lyapunov exponent on an
arc has zero arclength. -/
theorem ae_no_positive_rate (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 γ)
    (hlr : l ≤ r) (hD : ∀ x, |z (F x) - z x| ≤ D) (hK : 0 ≤ K)
    (h0 : ∀ n t, t ∈ Icc l r → z (velocity F γ n t) ≠ 0)
    (hcone : ∀ n t, t ∈ Icc l r → ‖velocity F γ n t‖ ≤ K * |z (velocity F γ n t)|) :
    ∀ᵐ t ∂arcLengthMeasure γ l r, ¬ ∃ c > (0:ℝ),
      Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * log ‖velocity F γ n t‖) atTop (𝓝 c) := by
  apply arcLengthMeasure_ac.ae_le
  filter_upwards [ae_velocity_subexp hf hg hlr hD hK h0 hcone,
    ae_restrict_mem measurableSet_Icc] with t ht ht'
  refine no_positive_rate (fun n => norm_pos_iff.mpr ?_) ht
  exact fun he => h0 n t ht' (by rw [he,map_zero])

end InvariantGraphs.CenterArc
