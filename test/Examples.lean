/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
import SmoothDynamics

/-! Regression tests using only the public umbrella import. -/

open SmoothDynamics MeasureTheory Metric Set
open scoped Topology NNReal ENNReal

section
variable {X : Type*} [MetricSpace X]

/-- The logarithm at zero must put the center in its own fast set for every cutoff. -/
example (T : X ≃ X) (τ : ℝ) (x : X) : x ∈ FastLeaves.leaf T τ x :=
  FastLeaves.mem_self T τ x

/-- The identity map admits no distinct backward-asymptotic pair. -/
example (τ : ℝ) (hτ : 0 ≤ τ) (x : X) : FastLeaves.leaf (Equiv.refl X) τ x = {x} := by
  ext y
  constructor
  · intro h
    have ht := FastLeaves.dist_tendsto_zero h hτ
    have he : x = y := by simpa using ht
    exact he.symm
  · rintro (rfl : y = x)
    exact FastLeaves.mem_self _ _ _

/-- Conditioning on a label assigns positive probability to its own fiber
even when individual fibers have zero ambient probability. -/
example [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, 0 < (ConditionalPlaques.law μ id x).real {x} := by
  apply ConditionalPlaques.ae_pos_of_relative_nhds measurable_id
  exact ae_of_all μ fun _ ↦ self_mem_nhdsWithin

/-- The diagonal section of the first projection preserves lower dimension. -/
example [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) :
    GraphDimension.lowerHD (μ.map (fun x ↦ (x, x))) = GraphDimension.lowerHD μ := by
  have hl : LipschitzWith 1 (fun x : X ↦ (x, x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp [Prod.dist_eq]
  have hp : LipschitzWith 1 (Prod.fst : X × X → X) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [NNReal.coe_one, one_mul, Prod.dist_eq] using
      (le_max_left (dist x.1 y.1) (dist x.2 y.2))
  exact le_antisymm (GraphDimension.lowerHD_map_le_of_lipschitz hl)
    (GraphDimension.lowerHD_le_of_section hl.continuous.measurable.aemeasurable
      hp (ae_of_all _ fun _ ↦ rfl))

end

/-- A rate comparison keeps the sign of a negative exponent. -/
example {u v : ℕ → ℝ} (hu : GrowthTransport.HasRate u (-2))
    (hv : GrowthTransport.HasRate v (-1)) (C : ℝ) (hC : 0 < C) :
    ¬ ∀ᶠ n in Filter.atTop, v n ≤ C * u n := by
  intro h
  exact (by norm_num : ¬ (-1 : ℝ) ≤ -2) (hv.le_of_bounded hu hC h)
