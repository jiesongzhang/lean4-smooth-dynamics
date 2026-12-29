import TheoremBBridge.ExampleWindowCut
import SmoothDynamicsErgodic.Basic

/-!
# Cylinder probabilities inside a shifted fine atom

The fine label records the graph's fast leaf. At time m, the law
conditioned on that label assigns the length-n base cylinder the
ratio of the fine cylinder probabilities at n and m.
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t τ r : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalCylinder
open SmoothDynamics.GrowthTransport

variable {P : MeasurablePartition X} {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
    {q : X → B} {g : X → X × Plane}

/-- Pull back the coarser cylinder by the time shift before evaluating
it under the conditional probability of the fine label. -/
private theorem shifted_mass_of_cylinders {Y A : Type}
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : Measure Y} [IsProbabilityMeasure ν] {f : Y → Y} {l : Y → A} {q : Y → B}
    (hf : MeasurePreserving f ν ν) (hl : Measurable l) (hq : Measurable q)
    (hi : MeasurableSpace.comap q ‹MeasurableSpace B› ≤
      (MeasurableSpace.comap q ‹MeasurableSpace B›).comap f)
    (he : ∀ᵐ x ∂ν, ∀ k : ℕ, atom f q x k =ᵐ[law ν q x] atom f l x k) :
    ∀ᵐ x ∂ν, ∀ m n : ℕ, m ≤ n →
      mass ν f q x n = mass ν f q x m * (law ν (q ∘ f^[m]) x).real (atom f l x n) := by
  have hall : ∀ᵐ x ∂ν, ∀ m : ℕ,
      Measure.map (f^[m]) (law ν (q ∘ f^[m]) x) = law ν q (f^[m] x) ∧
      ∀ k : ℕ, atom f q (f^[m] x) k =ᵐ[law ν q (f^[m] x)] atom f l (f^[m] x) k :=
    ae_all_iff.mpr fun m =>
      (SmoothDynamics.ConditionalTransport.ae_map_law (hf.iterate m) hq).and
        ((hf.iterate m).quasiMeasurePreserving.ae he)
  filter_upwards [hall,ae_add hf hq hi] with x hx hx' m n hmn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hpre : f^[m] ⁻¹' atom f l (f^[m] x) k = atom f l x (m+k) := by
    ext y
    simp only [atom,mem_preimage,mem_ofPred_eq,Nat.add_comm m k,Function.iterate_add_apply]
  rw [hx' m k]
  apply congrArg (mass ν f q x m * ·)
  unfold mass Measure.real
  rw [measure_congr ((hx m).2 k), ← (hx m).1,
    Measure.map_apply (hf.iterate m).measurable (measurableSet_atom hf.measurable hl _ _), hpre]

theorem shifted_mass (h : GraphProperties F g a b c)
    (hq : FastRefinement haar T F.toEquiv t g P.index q) :
    ∀ᵐ x ∂haar, ∀ m n : ℕ, m ≤ n →
      mass haar T q x n = mass haar T q x m *
        (law haar (q ∘ T^[m]) x).real (atom T P.index x n) := by
  have ht := ergodic_T.toMeasurePreserving
  have hsec : Function.Semiconj g T F.toEquiv := fun x => (h.invariant x).symm
  exact shifted_mass_of_cylinders ht P.measurable_index hq.meas hq.increasing
    (hq.cylinders ht hsec)

private theorem rate_of_step {q : X → B} (hq : Measurable q)
    (hi : MeasurableSpace.comap q ‹MeasurableSpace B› ≤
      (MeasurableSpace.comap q ‹MeasurableSpace B›).comap T)
    (hfin : FiniteStep haar T q) :
    ∀ᵐ x ∂haar, HasRate (mass haar T q x) (-stepRate haar T q) := by
  apply SmoothDynamicsErgodic.cylinder_rate_of_log ergodic_T hq hi hfin.1
  · exact integrable_neg_iff.mp hfin.2
  simp only [stepRate,integral_neg,neg_neg]

theorem cylinder_limits (h : GraphProperties F g a b c)
    (ht : 0 < t) (hl : t < log lam) (p : FastAtoms haar T t P)
    (hq : FastRefinement haar T F.toEquiv τ g P.index q)
    (hgen : NameGenerates haar T P.index)
    (heq : stepRate haar T P.index - stepRate haar T q = log lam - r) :
    ∀ᵐ x ∂haar, HasRate (mass haar T P.index x) (-log lam) ∧
      HasRate (mass haar T q x) (-r) := by
  obtain ⟨hfin,hr⟩ := entropy_of_partition ht hl p
  have hsec : Function.Semiconj g T F.toEquiv := fun x => (h.invariant x).symm
  have hqfin := (hq.conditional_invariance ergodic_T.toMeasurePreserving hsec
    P.measurable_index p.increasing hgen hfin).1
  have hqa : stepRate haar T q = r := by linarith
  rw [← hqa,← hr]
  exact (rate_of_step P.measurable_index p.increasing hfin).and
    (rate_of_step hq.meas hq.increasing hqfin)

end
end LedrappierYoung.CatModel
