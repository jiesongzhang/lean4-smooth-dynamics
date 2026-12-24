module

public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Countable codes for the pushforwards of a probability kernel -/

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal

namespace InvariantGraphs

/-- A standard Borel label identifying equal pushforward probabilities
of a Markov kernel under a jointly measurable family of maps. -/
theorem exists_pushforward_code {M N : Type} [MeasurableSpace M] [MeasurableSpace N]
    [CountablyGenerated N] (κ : Kernel M M) [IsMarkovKernel κ]
    {L : M → M → N} (hL : Measurable (Function.uncurry L)) :
    ∃ (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B) (b : M → B),
      Measurable b ∧ ∀ x y, b y = b x ↔ (κ y).map (L y) = (κ x).map (L x) := by
  let C := generateSetAlgebra (countableGeneratingSet N)
  have hc : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  let : Countable C := hc.to_subtype
  have hgen : generateFrom C = ‹MeasurableSpace N› :=
    generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet
  have hπ : IsPiSystem C := fun _ h _ h' _ => isSetAlgebra_generateSetAlgebra.inter_mem h h'
  let law (x : M) := (κ x).map (L x)
  have hm (x : M) : Measurable (L x) := hL.of_uncurry_left
  have prob (x : M) : IsProbabilityMeasure (law x) :=
    (Measure.isProbabilityMeasure_map_iff (hm x).aemeasurable).mpr inferInstance
  let b (x : M) (s : C) := law x s.val
  refine ⟨C → ℝ≥0∞, inferInstance, inferInstance, b, ?_, ?_⟩
  · refine Measurable.of_eval fun s => ?_
    have hs : MeasurableSet s.val := hgen ▸ measurableSet_generateFrom s.property
    have he : (fun x => b x s) = fun x => κ x (Prod.mk x ⁻¹' (Function.uncurry L ⁻¹' s.val)) :=
      funext fun x => Measure.map_apply (hm x) hs
    rw [he]
    exact Kernel.measurable_kernel_prodMk_left (hL hs)
  · intro x y
    change b y = b x ↔ law y = law x
    constructor
    · intro he
      let := prob y
      let := prob x
      exact ext_of_generate_finite C hgen.symm hπ
        (fun s hs => congrFun he ⟨s, hs⟩) (by simp)
    · intro he
      exact congrArg (fun m : Measure N => fun s : C => m s.val) he

end InvariantGraphs
