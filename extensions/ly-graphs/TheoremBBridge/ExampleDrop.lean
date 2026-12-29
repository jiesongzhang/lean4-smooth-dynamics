import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A proportion estimate from holes, by double counting

For each point of A consider a hole inside its R-ball. Counting pairs
(x,y) with x in A and y in the hole region B ∖ A needs no measurable
choice of the holes. The two section bounds suffice.
-/

open Set Metric MeasureTheory Real
open scoped ENNReal

namespace LedrappierYoung.Oscillation
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]

theorem count_pairs {A B : Set X} {R l u : ℝ} (hA : MeasurableSet A)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h : ∀ x ∈ A, l ≤ μ.real (closedBall x R ∩ B))
    (h' : ∀ y, μ.real (closedBall y R) ≤ u) :
    l * μ.real A ≤ u * μ.real B := by
  let S : Set (X × X) := {z | dist z.1 z.2 ≤ R}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  let ν := (μ.restrict A).prod (μ.restrict B)
  have h₁ : ENNReal.ofReal l * μ A ≤ ν S := by
    rw [Measure.prod_apply hS,← Measure.restrict_apply_univ (μ := μ) (s := A),
      ← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    have he : Prod.mk x ⁻¹' S = closedBall x R := by
      ext y
      simp only [S,mem_preimage,mem_ofPred_eq,mem_closedBall,dist_comm x y]
    rw [he, Measure.restrict_apply measurableSet_closedBall]
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (h x hx)
  have h₂ : ν S ≤ ENNReal.ofReal u * μ B := by
    rw [Measure.prod_apply_symm hS,← Measure.restrict_apply_univ (μ := μ) (s := B),
      ← lintegral_const]
    refine lintegral_mono fun y => ?_
    have he : (fun x => (x,y)) ⁻¹' S = closedBall y R := rfl
    rw [he, Measure.restrict_apply measurableSet_closedBall]
    refine (measure_mono inter_subset_left).trans ?_
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (h' y)
  have hc := ENNReal.toReal_mono (by finiteness) (h₁.trans h₂)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hl,
    ENNReal.toReal_ofReal hu] using hc

end
end LedrappierYoung.Oscillation
