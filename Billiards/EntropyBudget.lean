module

public import Mathlib

@[expose] public section

/-!
# Cubic cost of distinct tape cells

The cardinality bound is valid for an arbitrary path. Nearest-neighbour motion
is only used to locate the cells to be recorded relative to the initial head.
-/

namespace Billiards.Entropy

open Finset

/-- A lower bound on the number of collisions of a complete block. -/
def weight (k : ℤ) : ℕ := (k.natAbs + 1) ^ 2

theorem abs_succ_le_weight (k : ℤ) : k.natAbs + 1 ≤ weight k := by
  unfold weight
  nlinarith

theorem weight_pos (k : ℤ) : 0 < weight k :=
  lt_of_lt_of_le (Nat.succ_pos _) (abs_succ_le_weight k)

/-- At most half of a set of r distinct integers lie in the cheap central strip. -/
theorem cheap_cells (E : Finset ℤ) :
    2 * (E.filter (fun k => 4 * (k.natAbs + 1) < E.card)).card ≤ E.card := by
  let J := Finset.Icc (1 - (E.card : ℤ) / 4) ((E.card : ℤ) / 4)
  have h : E.filter (fun k => 4 * (k.natAbs + 1) < E.card) ⊆ J := by
    intro k hk
    have hx := (Finset.mem_filter.mp hk).2
    apply Finset.mem_Icc.mpr
    omega
  have h' := Finset.card_le_card h
  unfold J at h'
  rw [Int.card_Icc] at h'
  omega

/-- The cost of a set of tape cells, with an explicit universal constant. -/
theorem cubic_cost (E : Finset ℤ) :
    E.card ^ 3 ≤ 32 * ∑ k ∈ E, weight k := by
  let far := E.filter fun k => ¬ 4 * (k.natAbs + 1) < E.card
  have half : E.card ≤ 2 * far.card := by
    have a := cheap_cells E
    have b := Finset.card_filter_add_card_filter_not
      (s := E) (fun k => 4 * (k.natAbs + 1) < E.card)
    unfold far
    omega
  have bound : far.card * E.card ^ 2 ≤ 16 * ∑ k ∈ E, weight k := by
    calc
      _ = ∑ _k ∈ far, E.card ^ 2 := by simp
      _ ≤ ∑ k ∈ far, 16 * weight k := by
        apply Finset.sum_le_sum
        intro k hk
        have h : E.card ≤ 4 * (k.natAbs + 1) := le_of_not_gt (Finset.mem_filter.mp hk).2
        calc
          _ ≤ (4 * (k.natAbs + 1)) ^ 2 := Nat.pow_le_pow_left h 2
          _ = _ := by unfold weight; ring
      _ = 16 * ∑ k ∈ far, weight k := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  calc
    _ = E.card * E.card ^ 2 := by ring
    _ ≤ 2 * far.card * E.card ^ 2 := Nat.mul_le_mul_right _ half
    _ = 2 * (far.card * E.card ^ 2) := by ring
    _ ≤ 2 * (16 * ∑ k ∈ E, weight k) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

/-- Cells read in the first l steps, excluding the next head position. -/
def cells (k : ℕ → ℤ) (l : ℕ) := (Finset.range l).image k

theorem head_mem {k : ℕ → ℤ} {i l : ℕ} (hi : i < l) : k i ∈ cells k l :=
  Finset.mem_image_of_mem k (Finset.mem_range.mpr hi)

/-- Charging each visited cell only once gives a lower bound on cost. -/
theorem cubic_path (k : ℕ → ℤ) (l : ℕ) :
    (cells k l).card ^ 3 ≤ 32 * ∑ i ∈ Finset.range l, weight (k i) := by
  apply (cubic_cost _).trans
  apply Nat.mul_le_mul_left
  exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)

theorem head_bound {k : ℕ → ℤ} {l n : ℕ}
    (budget : ∑ i ∈ Finset.range l, weight (k i) ≤ n)
    {i : ℕ} (hi : i < l) : (k i).natAbs + 1 ≤ n := by
  apply (abs_succ_le_weight _).trans
  apply le_trans _ budget
  exact Finset.single_le_sum (f := fun j => weight (k j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)

theorem count_steps {k : ℕ → ℤ} {l n : ℕ}
    (budget : ∑ i ∈ Finset.range l, weight (k i) ≤ n) : l ≤ n := by
  apply le_trans _ budget
  calc
    _ = ∑ _i ∈ Finset.range l, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => weight_pos (k i))

/-- Integer intermediate value property for nearest-neighbour head motion. -/
theorem visit_between {k : ℕ → ℤ} (step : ∀ i, (k (i+1) - k i).natAbs ≤ 1)
    {j l : ℕ} (hj : j < l) {z : ℤ}
    (between : (k 0 ≤ z ∧ z ≤ k j) ∨ (k j ≤ z ∧ z ≤ k 0)) : z ∈ cells k l := by
  induction j with
  | zero =>
    have : z = k 0 := by omega
    rw [this]
    exact head_mem hj
  | succ j ih =>
    by_cases he : z = k (j + 1)
    · rw [he]
      exact head_mem hj
    · have := step j
      exact ih (by omega) (by omega)

theorem displacement {k : ℕ → ℤ} (step : ∀ i, (k (i+1) - k i).natAbs ≤ 1)
    {j l : ℕ} (hj : j < l) : (k j - k 0).natAbs + 1 ≤ (cells k l).card := by
  rcases le_total (k 0) (k j) with h | h
  · have sub : Finset.Icc (k 0) (k j) ⊆ cells k l :=
      fun _ hz => visit_between step hj (.inl (Finset.mem_Icc.mp hz))
    have b := Finset.card_le_card sub
    rw [Int.card_Icc] at b
    omega
  · have sub : Finset.Icc (k j) (k 0) ⊆ cells k l :=
      fun _ hz => visit_between step hj (.inr (Finset.mem_Icc.mp hz))
    have b := Finset.card_le_card sub
    rw [Int.card_Icc] at b
    omega

/-- A budget of m³ pays for at most 4m distinct cells. -/
theorem count_cells {k : ℕ → ℤ} {l m : ℕ}
    (budget : ∑ i ∈ Finset.range l, weight (k i) ≤ m ^ 3) :
    (cells k l).card ≤ 4 * m := by
  have upper : (cells k l).card ^ 3 ≤ (4 * m) ^ 3 := by
    apply (cubic_path k l).trans
    apply (Nat.mul_le_mul_left 32 budget).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide : 32 ≤ 4 ^ 3)
  by_contra! h
  exact (not_lt_of_ge upper) (Nat.pow_lt_pow_left h (by decide))

theorem window_bound {k : ℕ → ℤ} {l m : ℕ}
    (step : ∀ i, (k (i+1) - k i).natAbs ≤ 1)
    (budget : ∑ i ∈ Finset.range l, weight (k i) ≤ m ^ 3)
    {j : ℕ} (hj : j < l) : (k j - k 0).natAbs ≤ 4 * m := by
  have := (displacement step hj).trans (count_cells budget)
  omega

end Billiards.Entropy
