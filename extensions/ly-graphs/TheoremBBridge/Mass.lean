module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Mass distribution for metric balls

A power upper bound on the mass of small open balls gives a lower bound on
the Hausdorff dimension of every set of positive mass. The proof passes
from balls to arbitrary covering sets using a right limit in the radius.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A ball of radius slightly above the diameter covers the set when centered
at any point of it. Taking the limit also handles sets of diameter zero. -/
private theorem diameter_bound (μ : Measure X) [IsFiniteMeasure μ]
    (s C r₀ : ℝ) (hs : 0 ≤ s) (hr : 0 < r₀)
    (h : ∀ (x : X) (r : ℝ), 0 < r → r < r₀ → μ.real (Metric.ball x r) ≤ C * r ^ s)
    (A : Set X) (hA : Metric.ediam A ≤ ENNReal.ofReal (r₀ / 2)) :
    μ A ≤ ENNReal.ofReal C * Metric.ediam A ^ s := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hfin : Metric.ediam A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  have hd : Metric.diam A < r₀ :=
    lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (half_pos hr).le hA) (half_lt_self hr)
  have hcont : Continuous (fun r : ℝ => C * r ^ s) :=
    continuous_const.mul (Real.continuous_rpow_const hs)
  have hreal : μ.real A ≤ C * Metric.diam A ^ s := by
    apply ge_of_tendsto (hcont.continuousWithinAt (x := Metric.diam A) (s := Set.Ioi (Metric.diam A)))
    filter_upwards [Ioo_mem_nhdsGT hd] with r hrd
    have hsub : A ⊆ Metric.ball x r := fun y hy =>
      Metric.mem_ball.mpr ((Metric.dist_le_diam_of_mem' hfin hy hx).trans_lt hrd.1)
    exact (measureReal_mono hsub).trans
      (h x r (Metric.diam_nonneg.trans_lt hrd.1) hrd.2)
  have hpow : 0 ≤ Metric.diam A ^ s := Real.rpow_nonneg Metric.diam_nonneg s
  have hen := ENNReal.ofReal_le_ofReal hreal
  rw [ofReal_measureReal, ENNReal.ofReal_mul' hpow,
    ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs,
    Metric.diam, ENNReal.ofReal_toReal hfin] at hen
  exact hen

variable [BorelSpace X]

/-- Mass distribution principle with a uniform small-ball estimate.
No measurability of the set of positive mass is needed. -/
theorem mass_bound (μ : Measure X) [IsFiniteMeasure μ] (E : Set X)
    (hE : 0 < μ E) (s C r₀ : ℝ) (hr : 0 < r₀)
    (h : ∀ (x : X) (r : ℝ), 0 < r → r < r₀ → μ.real (Metric.ball x r) ≤ C * r ^ s) :
    ENNReal.ofReal s ≤ dimH E := by
  rcases le_total s 0 with hs | hs
  · rw [ENNReal.ofReal_of_nonpos hs]
    exact bot_le
  have hdom : (ENNReal.ofReal C)⁻¹ • μ ≤ μH[s] := by
    refine Measure.le_hausdorffMeasure s _ (ENNReal.ofReal (r₀ / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hr)) ?_
    intro A hA
    rw [smul_apply, smul_eq_mul]
    calc
      _ ≤ (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * Metric.ediam A ^ s) :=
        mul_le_mul_of_nonneg_left (diameter_bound μ s C r₀ hs hr h A hA) bot_le
      _ ≤ Metric.ediam A ^ s := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right (ENNReal.inv_mul_le_one _) bot_le).trans
          (one_mul _).le
  have hpos : 0 < μH[s] E := by
    refine lt_of_lt_of_le ?_ (hdom E)
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hE.ne'
  rw [ENNReal.ofReal_eq_coe_nnreal hs]
  exact le_dimH_of_hausdorffMeasure_ne_zero (d := ⟨s, hs⟩) hpos.ne'

end InvariantGraphs
