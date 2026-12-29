module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Finite names of standard Borel observations

Truncating a measurable injection into Cantor space gives finite observations
whose fibers decrease to singletons. After pullback by a measurable map, their
masses converge to the mass of the full observation fiber.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Filter Set
open scoped Topology

namespace InvariantGraphs

/-- Finite binary names separate points by successive refinement. -/
theorem exists_finite_names (Y : Type*) [MeasurableSpace Y] [StandardBorelSpace Y] :
    ∃ e : ∀ n : ℕ, Y → (Fin n → Bool), (∀ n, Measurable (e n)) ∧
      ∀ x : Y, Antitone (fun n => {y | e n y = e n x}) ∧
        (⋂ n, {y | e n y = e n x}) = {x} := by
  obtain ⟨f, hf, hinj⟩ := measurable_injection_nat_bool_of_countablySeparated Y
  let e (n : ℕ) (y : Y) (i : Fin n) := f y i.val
  refine ⟨e, fun n => measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp hf, ?_⟩
  intro x
  constructor
  · intro i j h y hy
    funext k
    exact congrFun (show e j y = e j x from hy) (Fin.castLE h k)
  · ext y
    rw [mem_iInter, mem_singleton_iff]
    constructor
    · intro h
      apply hinj
      funext n
      exact congrFun (show e (n + 1) y = e (n + 1) x from h (n + 1)) ⟨n, Nat.lt_succ_self _⟩
    · rintro rfl n
      rfl

/-- The probability of matching every observed bit is the limit of the
probabilities of matching finitely many bits. The measure need only be finite. -/
theorem tendsto_finite_name_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {e : ∀ n : ℕ, Y → (Fin n → Bool)} (he : ∀ n, Measurable (e n))
    (hsep : ∀ x : Y, Antitone (fun n => {y | e n y = e n x}) ∧
      (⋂ n, {y | e n y = e n x}) = {x})
    {c : X → Y} (hc : Measurable c) (κ : Measure X) [IsFiniteMeasure κ] (x : X) :
    Tendsto (fun n => κ.real {y | e n (c y) = e n (c x)}) atTop (𝓝 (κ.real {y | c y = c x})) := by
  let s (n : ℕ) := {y | e n (c y) = e n (c x)}
  have hanti : Antitone s := fun _ _ h => preimage_mono ((hsep (c x)).1 h)
  have heq : (⋂ n, s n) = {y | c y = c x} := by
    change (⋂ n, c ⁻¹' {w | e n w = e n (c x)}) = c ⁻¹' {c x}
    rw [← preimage_iInter, (hsep (c x)).2]
  have hmeas (n : ℕ) : MeasurableSet (s n) :=
    measurableSet_eq_fun ((he n).comp hc) measurable_const
  have h := tendsto_measure_iInter_atTop (μ := κ)
    (fun n => (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top κ _⟩
  rw [heq] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top κ _)).comp h

end InvariantGraphs
