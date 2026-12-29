module

public import SmoothDynamics.ConditionalTower
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A finite-label majorant on one conditioning fiber

The choice of a reference point in the good part of the fiber is local.
Neither the patch nor this choice needs to be measurable. Only the finite
observation is integrated in the resulting bound.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower

namespace InvariantGraphs

variable {X Y ι : Type*} [MeasurableSpace X]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {g : X → ι}

/-- A likelihood ratio on a finite observation has expectation at most
the mass of its numerator. Zero-probability cells contribute zero. -/
theorem lintegral_finite_ratio_le (ν : Measure X) [IsFiniteMeasure ν]
    (hg : Measurable g) {R : ι → ℝ} (hR : ∀ i, 0 ≤ R i) :
    (∫⁻ y, ENNReal.ofReal (R (g y) / ν.real {z | g z = g y}) ∂ν) ≤
      ENNReal.ofReal (∑ i, R i) := by
  let v (i : ι) := ENNReal.ofReal (R i / ν.real {z | g z = i})
  change (∫⁻ y, v (g y) ∂ν) ≤ _
  rw [← lintegral_map (measurable_of_countable v) hg, lintegral_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hR i)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Measure.map_apply hg (measurableSet_singleton i)]
  have h : 0 ≤ ν.real {z | g z = i} := measureReal_nonneg
  have he : ν (g ⁻¹' {i}) = ENNReal.ofReal (ν.real {z | g z = i}) :=
    (ENNReal.ofReal_toReal (measure_ne_top ν {z | g z = i})).symm
  unfold v
  rw [he, ← ENNReal.ofReal_mul (div_nonneg (hR i) h)]
  apply ENNReal.ofReal_le_ofReal
  rcases h.eq_or_lt with heq | hp
  · rw [← heq, mul_zero]
    exact hR i
  · exact (div_mul_cancel₀ _ hp.ne').le

variable [StandardBorelSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {x : X}
    {Q : X → ι → ℝ} {S K : Set X} {θ ε : ℝ} {W : X → ℝ}

/-- On a fixed conditioning fiber, dominate the exponential weight on a
patch by a function of the finite next observation with controlled integral.
The exceptional part costs `θ`, and the oscillation of the good reference
probabilities costs at most `ε` per cell. -/
theorem exists_windowMajorant
    (hg : Measurable g) (hθ : 0 < θ) (hε : 0 < ε)
    (hQ : ∀ y i, 0 ≤ Q y i) (hsum : ∀ y, ∑ i, Q y i = 1)
    (hout : ∀ y ∉ K, Real.exp (W y) ≤ θ)
    (hin : ∀ y ∈ K, Real.exp (W y) * (law μ a y).real {z | g z = g y} ≤ Q y (g y))
    (hpos : ∀ y ∈ K, 0 < (law μ a y).real {z | g z = g y})
    (hosc : ∀ y ∈ S ∩ K, ∀ z ∈ S ∩ K, a y = a z → ∀ i, Q y i ≤ Q z i + ε) :
    ∃ u : ι → ℝ≥0∞, (∀ y ∈ S, a y = a x → ENNReal.ofReal (Real.exp (W y)) ≤ u (g y)) ∧
      (∫⁻ y, u (g y) ∂law μ a x) ≤ ENNReal.ofReal (1 + θ + Fintype.card ι * ε) := by
  have hex : ∃ z, ∀ y ∈ S ∩ K, a y = a x → ∀ i, Q y i ≤ Q z i + ε := by
    by_cases h : ∃ z ∈ S ∩ K, a z = a x
    · obtain ⟨z, hz, he⟩ := h
      exact ⟨z, fun y hy hxy => hosc y hy z hz (hxy.trans he.symm)⟩
    · exact ⟨x, fun y hy hxy => (h ⟨y, hy, hxy⟩).elim⟩
  obtain ⟨z, hz⟩ := hex
  let R (i : ι) := Q z i + ε
  let v (i : ι) := ENNReal.ofReal (R i / (law μ a x).real {w | g w = i})
  have hR (i : ι) : 0 ≤ R i := add_nonneg (hQ z i) hε.le
  refine ⟨fun i => ENNReal.ofReal θ + v i, ?_, ?_⟩
  · intro y hy hxy
    by_cases hk : y ∈ K
    · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      have he := law_eq_of_label_eq (μ := μ) hxy
      rw [← he]
      exact (le_div_iff₀ (hpos y hk)).mpr ((hin y hk).trans (hz y ⟨hy, hk⟩ hxy (g y)))
    · exact le_add_right (ENNReal.ofReal_le_ofReal (hout y hk))
  · have hm : ∑ i, R i = 1 + Fintype.card ι * ε := by
      simp only [R, Finset.sum_add_distrib, hsum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    have hi := lintegral_finite_ratio_le (law μ a x) hg hR
    change (∫⁻ y, v (g y) ∂law μ a x) ≤ _ at hi
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    refine (add_le_add le_rfl hi).trans_eq ?_
    rw [← ENNReal.ofReal_add hθ.le (Finset.sum_nonneg (fun i _ => hR i)), hm]
    congr 1
    ring

end InvariantGraphs
