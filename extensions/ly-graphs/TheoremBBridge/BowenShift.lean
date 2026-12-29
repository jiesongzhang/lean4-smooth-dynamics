import TheoremBBridge.BowenUniform
import TheoremBBridge.BowenProduct
import TheoremBBridge.BowenPowers

/-!
# A family of examples at arbitrarily many speeds

Take a finite product of two-sided shifts, with any positive integer
number of shift steps in each coordinate per unit time. In the maximum
of the dyadic prefix metrics every ergodic joining satisfies the exact
dimension and projection formulas. No geometric or conditional-measure
input remains.
-/

open MeasureTheory Set
open scoped Classical

namespace InvariantGraphs.Bowen

open ShiftModel

attribute [local instance] PiNat.metricSpace

section One

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A]

theorem shift_lip : LipschitzWith 2 (shift A) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  push_cast
  linarith [shift_forward x y]

theorem shift_inverse_lip : LipschitzWith 2 (shift A).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := shift_lip.dist_le_mul x.swap y.swap
  rw [show (shift A).symm x = (shift A x.swap).swap from rfl,
    show (shift A).symm y = (shift A y.swap).swap from rfl]
  have hs (z w : Space A) : dist z.swap w.swap = dist z w := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_comm _ _
  simpa only [hs] using h

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem future_symbol (x : Space A) (n i : ℕ) :
    ((shift A)^[n] x).1 i = x.1 (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((shift A)^[n] x).1 (i+1) = _
    rw [ih, show i + 1 + n = i + (n+1) by omega]

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem past_symbol (x : Space A) (n i : ℕ) :
    ((shift A).symm^[n] x).2 i = x.2 (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((shift A).symm^[n] x).2 (i+1) = _
    rw [ih, show i + 1 + n = i + (n+1) by omega]

/-- Agreement symbol by symbol on a two-sided interval controls
the metric diameter. -/
theorem shift_diameter : DiameterBound (shift A) 1 2 (Real.log 2) (Real.log 2) := by
  intro n m x y hf hb
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div, Prod.dist_eq]
  refine lt_of_le_of_lt (max_le_max ?_ ?_) (lt_mul_of_one_lt_left (by positivity) one_lt_two)
  · apply PiNat.mem_cylinder_iff_dist_le.mp
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    have h := hf i hi.le
    rw [Prod.dist_eq, max_lt_iff] at h
    have he := PiNat.apply_eq_of_dist_lt (n := 0) (by simpa only [pow_zero] using h.1) le_rfl
    simpa only [future_symbol, zero_add] using he
  · apply PiNat.mem_cylinder_iff_dist_le.mp
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    have h := hb i hi.le
    rw [Prod.dist_eq, max_lt_iff] at h
    have he := PiNat.apply_eq_of_dist_lt (n := 0) (by simpa only [pow_zero] using h.2) le_rfl
    simpa only [past_symbol, zero_add] using he

theorem shift_bounds [MeasurableSpace A] (μ : Measure (Space A)) :
    Bounds μ (shift A) univ (Real.log 2) (Real.log 2) 1 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine Bounds.of_uniform μ h2 h2 zero_lt_one zero_lt_one zero_lt_two ?_ ?_ shift_diameter
  · intro x y _
    simpa [Real.exp_log zero_lt_two] using shift_lip.dist_le_mul x y
  · intro x y _
    simpa [Real.exp_log zero_lt_two] using shift_inverse_lip.dist_le_mul x y

end One

namespace Shifts
noncomputable section

variable {ι : Type} [Fintype ι] (A : ι → Type) (k : ι → ℕ)

/-- Each time step reads k i symbols in coordinate i. -/
def maps (i : ι) : Space (A i) ≃ Space (A i) := iterate (shift (A i)) (k i)

def rate (i : ι) := (k i : ℝ) * Real.log 2

variable [∀ i, Fintype (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, BorelSpace (A i)]
    {μ : Measure ((i : ι) → Space (A i))}

omit [Fintype ι] in
theorem admissible (hk : ∀ i, 0 < k i) :
    Product.Admissible μ (maps A k) (rate k) (rate k) := by
  intro i
  refine ⟨(shift_lip.continuous.iterate (k i)).measurable, univ, ?_⟩
  exact (shift_bounds (μ.map (fun x => x i))).power shift_lip.continuous
    shift_inverse_lip.continuous (hk i)

variable [IsProbabilityMeasure μ]

/-- Arbitrary ergodic joinings of positive powers of shifts. -/
theorem exact (hk : ∀ i, 0 < k i) (ht : Ergodic (Product.action (maps A k)) μ) :
    InvariantGraphs.LedrappierYoung.Exact μ
      (2 * weighted (rate k) (Product.score μ (maps A k)) Finset.univ) := by
  rw [two_mul]
  exact Product.exact ht (admissible A k hk)

/-- Dimension equality under projection holds precisely when the
projection loses no KS entropy at any of the speed cuts. -/
theorem projection (hk : ∀ i, 0 < k i) (ht : Ergodic (Product.action (maps A k)) μ)
    (s : Finset ι) :
    Comparison μ (μ.map (Product.project s)) (rate k) (rate k)
      (Product.score μ (maps A k)) (fun u => Product.score μ (maps A k) (u ∩ s)) Finset.univ :=
  Product.projection ht (admissible A k hk) s

end
end Shifts
end InvariantGraphs.Bowen
