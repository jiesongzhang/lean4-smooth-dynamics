module

public import PesinBridge.Tube
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Backward log Jacobian distortion on fast leaves

The first term compares the values at time `-1`. The pointwise Hölder
constant can grow exponentially into the past provided the contraction
of the leaf compensates for that growth. Strict fast membership supplies
slack at the threshold. On a closed tube we ask for a strict gap and
obtain uniform bounds on the sum and on the density.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] {f : X ≃ X} {φ : X → ℝ} {x y z : X}
    {β C ε t R : ℝ}

/-- Pairwise Hölder control along the backward orbit. Only the two
points under consideration need to be compared at each time. -/
def PastHolder (f : X ≃ X) (φ : X → ℝ) (β C ε : ℝ) (x y : X) : Prop :=
  ∀ n : ℕ, |φ (f.symm^[n + 1] x) - φ (f.symm^[n + 1] y)| ≤
    C * Real.exp (ε * ((n : ℝ) + 1)) * dist (f.symm^[n + 1] x) (f.symm^[n + 1] y) ^ β

/-- A global Hölder function has zero growth of the Hölder constant. -/
theorem pastHolder_of_holderWith {K α : ℝ≥0} (hφ : HolderWith K α φ) :
    PastHolder f φ α K 0 x y := by
  intro n
  simpa only [Real.dist_eq, zero_mul, Real.exp_zero, mul_one] using
    hφ.dist_le (f.symm^[n + 1] x) (f.symm^[n + 1] y)

/-- The geometric majorant depends only on the tube parameters and the
pairwise distortion constants. -/
theorem PastHolder.term_bound (hφ : PastHolder f φ β C ε x y)
    (hβ : 0 < β) (hC : 0 ≤ C) (hgap : ε ≤ β * t) (hR : 0 ≤ R)
    {n : ℕ} (hd : dist (f.symm^[n + 1] x) (f.symm^[n + 1] y) ≤
      R * Real.exp (-t * ((n : ℝ) + 1))) :
    |φ (f.symm^[n + 1] x) - φ (f.symm^[n + 1] y)| ≤
      C * R ^ β * Real.exp (ε - β * t) ^ n := by
  calc
    _ ≤ _ := hφ n
    _ ≤ C * Real.exp (ε * ((n : ℝ) + 1)) * (R * Real.exp (-t * ((n : ℝ) + 1))) ^ β :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd hβ.le)
        (mul_nonneg hC (Real.exp_pos _).le)
    _ = C * R ^ β * Real.exp (((n : ℝ) + 1) * (ε - β * t)) := by
      rw [Real.mul_rpow hR (Real.exp_pos _).le, ← Real.exp_mul,
        show ((n : ℝ) + 1) * (ε - β * t) =
          ε * ((n : ℝ) + 1) + -t * ((n : ℝ) + 1) * β by ring, Real.exp_add]
      ring
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
          (le_add_of_nonneg_right zero_le_one) (sub_nonpos.mpr hgap)))
        (mul_nonneg hC (Real.rpow_nonneg hR _))

/-- The strict cutoff in the fast-leaf definition allows equality in
the exponent comparison for a single pair. -/
theorem summable_backwardLogJac_of_fastLeaf (hβ : 0 < β) (hC : 0 ≤ C)
    (hgap : ε ≤ β * t) (hφ : PastHolder f φ β C ε x y) (hy : y ∈ FastLeaf f t x) :
    Summable (fun n : ℕ => φ (f.symm^[n + 1] x) - φ (f.symm^[n + 1] y)) := by
  obtain ⟨r, hr, K, hK, hd⟩ := hy
  have hg := hgap.trans_lt (mul_lt_mul_of_pos_left hr hβ)
  have hq : Real.exp (ε - β * r) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hg)
  apply ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left
    (C * K ^ β)).of_norm_bounded_eventually_nat
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hd] with n hn
  rw [Real.norm_eq_abs]
  exact hφ.term_bound hβ hC hg.le hK (by simpa only [Nat.cast_add, Nat.cast_one] using hn)

/-- Uniform distortion for a point and the center of a closed backward tube.
The density is bounded below by the strictly positive number `exp (-B)`. -/
theorem backwardJac_bounds_of_tube (hβ : 0 < β) (hC : 0 ≤ C)
    (hgap : ε < β * t) (hφ : PastHolder f φ β C ε x y) (hy : y ∈ Tube f t R x) :
    let B := C * R ^ β / (1 - Real.exp (ε - β * t))
    let a := fun n : ℕ => φ (f.symm^[n + 1] x) - φ (f.symm^[n + 1] y)
    Summable a ∧ |∑' n, a n| ≤ B ∧
      Real.exp (-B) ≤ Real.exp (∑' n, a n) ∧ Real.exp (∑' n, a n) ≤ Real.exp B := by
  intro B a
  have hR : 0 ≤ R := (dist_nonneg (x := x) (y := y)).trans (by simpa using hy 0)
  have hq : Real.exp (ε - β * t) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hgap)
  have hs := (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left (C * R ^ β)
  have hd (n : ℕ) : ‖a n‖ ≤ C * R ^ β * Real.exp (ε - β * t) ^ n := by
    rw [Real.norm_eq_abs]
    exact hφ.term_bound hβ hC hgap.le hR (by simpa only [Nat.cast_add, Nat.cast_one] using hy (n + 1))
  have hb : |∑' n, a n| ≤ B := by
    have h := tsum_of_norm_bounded hs.hasSum hd
    rwa [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq,
      ← div_eq_mul_inv] at h
  exact ⟨Summable.of_norm_bounded hs hd, hb, Real.exp_le_exp.mpr (abs_le.mp hb).1,
    Real.exp_le_exp.mpr (abs_le.mp hb).2⟩

/-- Two arbitrary points in the same tube are compared with twice
its radius. -/
theorem backwardJac_bounds_of_mem_tube (hβ : 0 < β) (hC : 0 ≤ C)
    (hgap : ε < β * t) (hφ : PastHolder f φ β C ε y z)
    (hy : y ∈ Tube f t R x) (hz : z ∈ Tube f t R x) :
    let B := C * (2 * R) ^ β / (1 - Real.exp (ε - β * t))
    let a := fun n : ℕ => φ (f.symm^[n + 1] y) - φ (f.symm^[n + 1] z)
    Summable a ∧ |∑' n, a n| ≤ B ∧
      Real.exp (-B) ≤ Real.exp (∑' n, a n) ∧ Real.exp (∑' n, a n) ≤ Real.exp B := by
  apply backwardJac_bounds_of_tube (R := 2 * R) hβ hC hgap hφ
  intro n
  refine (dist_triangle _ (f.symm^[n] x) _).trans ?_
  rw [dist_comm _ (f.symm^[n] x), two_mul, add_mul]
  exact add_le_add (hy n) (hz n)

/-- The corresponding bounds for the extended nonnegative density used
in a measure with density. -/
theorem backwardJacWeight_bounds_of_tube (hβ : 0 < β) (hC : 0 ≤ C)
    (hgap : ε < β * t) (hφ : PastHolder f φ β C ε x y) (hy : y ∈ Tube f t R x) :
    let B := C * R ^ β / (1 - Real.exp (ε - β * t))
    let a := fun n : ℕ => φ (f.symm^[n + 1] x) - φ (f.symm^[n + 1] y)
    let w := ENNReal.ofReal (Real.exp (∑' n, a n))
    Summable a ∧ ENNReal.ofReal (Real.exp (-B)) ≤ w ∧ w ≤ ENNReal.ofReal (Real.exp B) := by
  obtain ⟨hs, _, hlo, hhi⟩ := backwardJac_bounds_of_tube hβ hC hgap hφ hy
  exact ⟨hs, ENNReal.ofReal_le_ofReal hlo, ENNReal.ofReal_le_ofReal hhi⟩

end InvariantGraphs
