import PesinBridge.CResult
import Mathlib.Topology.MetricSpace.Holder

/-!
# Pointwise criteria for the oscillation bound

As in the pointwise argument of `TheoremC.lean` in the original Lean
project, one countable family of powers deals with all exponents and
constants that may depend on the center.
-/

open Filter Set MeasureTheory Real
open scoped Topology NNReal

namespace InvariantGraphs

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    {μ : Measure X} {f : X ≃ X} {φ : X → Y} {t q γ a : ℝ}

/-- Pointwise control at a power strictly above q. Both the power and the
constant may depend on the center. -/
def LeafPowerAbove (f : X ≃ X) (t : ℝ) (φ : X → Y) (x : X) (q : ℝ) : Prop :=
  ∃ θ C : ℝ, q < θ ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, leafOscillation f t φ x r ≤ C * r ^ θ

theorem ae_no_leafPowerAbove [CompactSpace Y]
    (lo : ∀ θ : ℝ, q < θ → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ y ∈ leafBall f t r x, r ^ θ < dist (φ x) (φ y)) :
    ∀ᵐ x ∂μ, ¬ LeafPowerAbove f t φ x q := by
  obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto q
  filter_upwards [ae_all_iff.mpr fun n => lo _ (hu n)] with x hx hbetter
  obtain ⟨θ, C, hθ, hc⟩ := hbetter
  obtain ⟨i, hi⟩ := (ht.eventually_lt_const hθ).exists
  have hp := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hi)).eventually (eventually_gt_atTop C)
  obtain ⟨r, hr, ht', ⟨y, hy, hu'⟩, hC⟩ :=
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (hp.and ((hx i).and hc))).exists
  rw [rpow_sub hr, lt_div_iff₀ (rpow_pos_of_pos hr _)] at ht'
  exact ((ht'.trans hu').trans_le (dist_le_leafOscillation hy)).not_ge hC

omit [MeasurableSpace X] in
theorem leafPowerAbove_of_holder {K α : ℝ≥0} (h : HolderWith K α φ) (hα : 0 < α)
    (f : X ≃ X) (t : ℝ) (x : X) : LeafPowerAbove f t φ x 0 := by
  refine ⟨α, K, NNReal.coe_pos.mpr hα, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine leafOscillation_le hr fun y hy => ?_
  exact (h.dist_le x y).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow dist_nonneg (leafBall_dist_lt hy).le α.coe_nonneg) K.coe_nonneg)

/-- A positive-measure set of pointwise leafwise Hölder bounds already
rules out the zero exponent. -/
theorem positive_rate_of_leafPowerAbove [CompactSpace Y] (hγ : 0 ≤ γ)
    (lo : ∀ θ : ℝ, γ/a < θ → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ y ∈ leafBall f t r x, r ^ θ < dist (φ x) (φ y))
    (hp : ∃ᵐ x ∂μ, LeafPowerAbove f t φ x 0) : 0 < γ := by
  rcases hγ.eq_or_lt with h | h
  · rw [← h, zero_div] at lo
    exact (hp (ae_no_leafPowerAbove lo)).elim
  exact h

theorem positive_rate_of_holder [CompactSpace Y] [NeZero μ] (hγ : 0 ≤ γ)
    (lo : ∀ θ : ℝ, γ/a < θ → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ y ∈ leafBall f t r x, r ^ θ < dist (φ x) (φ y))
    {K α : ℝ≥0} (hh : HolderWith K α φ) (hα : 0 < α) : 0 < γ :=
  positive_rate_of_leafPowerAbove hγ lo
    (ae_of_all _ (leafPowerAbove_of_holder hh hα f t)).frequently

/-- Real-valued Hölder constants suffice. No sign needs to be imposed
on the constant since replacing it by its maximum with zero is harmless. -/
theorem positive_rate_of_power [CompactSpace Y] [NeZero μ] (hγ : 0 ≤ γ)
    (lo : ∀ θ : ℝ, γ/a < θ → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ y ∈ leafBall f t r x, r ^ θ < dist (φ x) (φ y)) :
    ∀ C θ : ℝ, 0 < θ → (∀ x y, dist (φ x) (φ y) ≤ C * dist x y ^ θ) → 0 < γ := by
  intro C θ hθ hh
  apply positive_rate_of_leafPowerAbove hγ lo
  apply Eventually.frequently
  refine ae_of_all _ fun x => ⟨θ, max 0 C, hθ, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine leafOscillation_le hr fun y hy => ?_
  exact (hh x y).trans (mul_le_mul (le_max_right _ _)
    (rpow_le_rpow dist_nonneg (leafBall_dist_lt hy).le hθ.le)
    (rpow_nonneg dist_nonneg _) (le_max_left _ _))

/-- At positive loss, neither a large upper logarithmic exponent nor
pointwise Hölder control above the vertical threshold occurs on any
set of positive outer measure. -/
theorem ae_leaf_obstruction [CompactSpace Y] {b A : ℝ} (ha : 0 < a) (hgb : γ ≤ b)
    (lo : ∀ θ : ℝ, γ/a < θ → ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ y ∈ leafBall f t r x, r ^ θ < dist (φ x) (φ y))
    (hband : ∀ᵐ x ∂μ, CBand (leafOscillation f t φ x) (γ/A) (γ/a)) :
    ∀ᵐ x ∂μ,
      limsup (fun r => log (leafOscillation f t φ x r) / log r) (𝓝[>] 0) ≤ b/a ∧
      ¬ LeafPowerAbove f t φ x (b/a) := by
  have hle := div_le_div_of_nonneg_right hgb ha.le
  filter_upwards [hband, ae_no_leafPowerAbove lo] with x hx hn
  refine ⟨hx.2.2.1.trans hle, ?_⟩
  rintro ⟨θ, C, hθ, hc⟩
  exact hn ⟨θ, C, hle.trans_lt hθ, hc⟩

end InvariantGraphs
