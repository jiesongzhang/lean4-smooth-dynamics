import TheoremBBridge.BowenFactor

/-!
# Direct statements for ergodic probabilities on finite products

The coordinate spaces can differ. The product carries the maximum
metric and the probability need not be a product measure. In particular
the criterion applies to singular and graph-supported joinings.
-/

open MeasureTheory Set ErgodicTheory.Entropy
open scoped Classical

namespace InvariantGraphs.Bowen.Product

noncomputable section

variable {ι : Type} [Fintype ι] {Y : ι → Type}
    [∀ i, MetricSpace (Y i)] [∀ i, MeasurableSpace (Y i)]
    {μ : Measure ((i : ι) → Y i)} {g : ∀ i, Y i ≃ Y i} {a b : ι → ℝ}

/-- Product transformation, acting coordinatewise. -/
def action (g : ∀ i, Y i ≃ Y i) : ((i : ι) → Y i) ≃ ((i : ι) → Y i) :=
  Equiv.piCongrRight g

def project (s : Finset ι) (x : (i : ι) → Y i) : (i : s) → Y i := fun i => x i

/-- KS entropy of a coordinate projection. -/
def score (μ : Measure ((i : ι) → Y i)) (g : ∀ i, Y i ≃ Y i) (s : Finset ι) : ℝ :=
  (ksEntropy (μ.map (project s)) (action (fun i : s => g i))).toReal

/-- The geometric test is performed on each marginal separately. -/
def Admissible (μ : Measure ((i : ι) → Y i)) (g : ∀ i, Y i ≃ Y i) (a b : ι → ℝ) : Prop :=
  ∀ i, Measurable (g i) ∧ ∃ (S : Set (Y i)) (ε : ℝ),
    Bounds (μ.map (fun x => x i)) (g i) S (a i) (b i) ε

variable [∀ i, CompactSpace (Y i)] [∀ i, BorelSpace (Y i)]

def coordinates (H : Admissible μ g a b) : Coordinates μ (action g) Y a b where
  π := fun i x => x i
  g := g
  m := fun i => μ.map (fun x => x i)
  S := fun i => (H i).2.choose
  ε := fun i => (H i).2.choose_spec.choose
  meas := fun i => (H i).1
  inv := fun i => GeometricBound.inverse_measurable (H i).1
  proj := fun i => ⟨measurable_pi_apply i, rfl⟩
  comm := fun _ _ => rfl
  bound := fun i => (H i).2.choose_spec.choose_spec

theorem all_measure (H : Admissible μ g a b) :
    (coordinates H).Measures id Finset.univ := by
  refine ⟨univ, 1, 1, ae_of_all _ mem_univ, zero_lt_one, zero_lt_one, fun x _ y _ => ⟨?_, ?_⟩⟩
  · intro i _
    rw [one_mul]
    exact dist_le_pi_dist x y i
  · intro r hr h
    rw [one_mul]
    exact (dist_pi_lt_iff hr).mpr fun i => h i (Finset.mem_univ _)

variable [IsProbabilityMeasure μ]

/-- Exact local and Hausdorff dimensions for the whole joining. -/
theorem exact (ht : Ergodic (action g) μ) (H : Admissible μ g a b) :
    InvariantGraphs.LedrappierYoung.Exact μ
      (weighted a (score μ g) Finset.univ + weighted b (score μ g) Finset.univ) :=
  (coordinates H).exact ht (MeasurePreserving.id μ) (all_measure H)

/-- Exact formula and equality criterion for every coordinate projection. -/
theorem projection (ht : Ergodic (action g) μ) (H : Admissible μ g a b) (s : Finset ι) :
    Comparison μ (μ.map (project s)) a b (score μ g) (fun u => score μ g (u ∩ s)) Finset.univ := by
  let C := coordinates H
  let := C.project_probability s
  exact C.compare_images ht (Finset.subset_univ s) (MeasurePreserving.id μ)
    (C.project_preserving s) (all_measure H) (C.project_measures s)

end
end InvariantGraphs.Bowen.Product
