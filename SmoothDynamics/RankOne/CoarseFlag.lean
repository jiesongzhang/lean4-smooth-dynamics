/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseDelete
import Mathlib.Tactic.Abel

/-!
# The endpoint-deletion induction

At each stage the deleted projections annihilate one another, and the
sum of their differentials plus the remaining projection is the
identity. The last parent is the zero germ. This yields a continuous
splitting by smoothly parametrized plaques without choosing any global
frame in their tangent bundles.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R U : ℕ → X → E → E} {N n : ℕ} {k : X → E → E} {d : Set X}

/-- Smooth parametrizations for all slopes, with mutually annihilating
tangent projections giving a direct sum on the full stable space. -/
structure Splitting (R : ℕ → X → E → E) (N : ℕ) (U : ℕ → X → E → E) : Prop where
  block : ∀ i, i < N → Block R i (U i)
  cross : ∀ x z i j, i < N → j < N → i ≠ j → lin (U i) x (lin (U j) x z) = 0
  total : ∀ x z, ∑ i ∈ Finset.range N, lin (U i) x z = z

theorem Splitting.continuous [FiniteDimensional ℝ E] (S : Splitting R N U) (i : ℕ) (hi : i < N) :
    Continuous (lin (U i)) :=
  (S.block i hi).germ.continuous_linear_part

/-- Induction invariant before deleting slope n. -/
structure Stage (R : ℕ → X → E → E) (n : ℕ) (U : ℕ → X → E → E) (k : X → E → E) : Prop where
  germ : Germ k
  parent : Parent R n k
  block : ∀ i, i < n → Block R i (U i)
  cross : ∀ x z i j, i < n → j < n → i ≠ j → lin (U i) x (lin (U j) x z) = 0
  balance : ∀ x z, (∑ i ∈ Finset.range n, lin (U i) x z) + lin k x z = z

namespace Stage

theorem annihilate (P : Stage R n U k) {i : ℕ} (hi : i < n) (x : X) (z : E) :
    lin (U i) x (lin k x z) = 0 ∧ lin k x (lin (U i) x z) = 0 := by
  have h := Finset.mem_range.mpr hi
  have hP := (P.block i hi).linear_projection x z
  constructor
  · have hs := congrArg (lin (U i) x) (P.balance x z)
    rw [map_add, map_sum, Finset.sum_eq_single_of_mem i h
      (fun j hj hji ↦ P.cross x z i j hi (Finset.mem_range.mp hj) hji.symm), hP] at hs
    exact add_left_cancel (hs.trans (add_zero _).symm)
  · have hs := P.balance x (lin (U i) x z)
    rw [Finset.sum_eq_single_of_mem i h
      (fun j hj hji ↦ P.cross x z j i (Finset.mem_range.mp hj) hi hji), hP] at hs
    exact add_left_cancel (hs.trans (add_zero _).symm)

theorem extend [FiniteDimensional ℝ E] (P : Stage R n U k) (A : Endpoints R N)
    (hd : Dense d) (S : Returns R N d) (hn : n < N) (hwall : ∀ x : d, Wall R n x.val) :
    ∃ U' k', Stage R (n + 1) U' k' := by
  obtain ⟨v, k', V, hk', hp, hf, hD⟩ := A.delete hd S hn hwall P.germ P.parent
  refine ⟨update U n v, k', hk', hp, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | him
    · rw [update_self]
      exact V
    · rw [update_of_ne him.ne]
      exact P.block i him
  · intro x z i j hi hj hij
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | him
    · have hj' := lt_of_le_of_ne (Nat.le_of_lt_succ hj) hij.symm
      rw [update_self, update_of_ne hj'.ne, ← (hf x (lin (U j) x z)).2,
        (P.annihilate hj' x z).2, map_zero]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hjm
    · rw [update_self, update_of_ne him.ne, ← (hf x z).1, (P.annihilate him x _).1]
    rw [update_of_ne him.ne, update_of_ne hjm.ne]
    exact P.cross x z i j him hjm hij
  · intro x z
    rw [Finset.sum_range_succ, update_self, hD]
    have hs : (∑ i ∈ Finset.range n, lin (update U n v i) x z) =
        ∑ i ∈ Finset.range n, lin (U i) x z :=
      Finset.sum_congr rfl fun i hi ↦ by rw [update_of_ne (Finset.mem_range.mp hi).ne]
    rw [hs]
    refine Eq.trans ?_ (P.balance x z)
    abel

end Stage

/-- Every initial segment of the chosen order can be deleted. The
remaining parent and each removed slope have smooth parametrizations
with a uniform radius and uniform derivative bounds. -/
theorem Endpoints.stages [FiniteDimensional ℝ E] (A : Endpoints R N) (hd : Dense d)
    (S : Returns R N d) (hwall : ∀ i, i < N → ∀ x : d, Wall R i x.val) (hn : n ≤ N) :
    ∃ U k, Stage R n U k := by
  induction n with
  | zero =>
    refine ⟨R, _, Germ.identity, Eventually.of_forall fun z x ↦ ?_,
      fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ _ _ _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun x z ↦ ?_⟩
    · exact ⟨fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, fun _ ↦ rfl⟩
    · simp [lin]
  | succ n ih =>
    obtain ⟨U, k, P⟩ := ih (Nat.le_of_succ_le hn)
    exact P.extend A hd S hn (hwall n hn)

/-- The slope splitting in a full stable chart. Periodic wall
extensions can be supplied separately at each parent and center. -/
theorem Endpoints.split [FiniteDimensional ℝ E] (A : Endpoints R N) (hd : Dense d)
    (S : Returns R N d) (hwall : ∀ i, i < N → ∀ x : d, Wall R i x.val) :
    ∃ U, Splitting R N U := by
  obtain ⟨U, k, P⟩ := A.stages hd S hwall le_rfl
  refine ⟨U, P.block, P.cross, fun x z ↦ ?_⟩
  have he : k x =ᶠ[𝓝 (0 : E)] (fun _ ↦ 0) := by
    filter_upwards [P.parent, P.germ.small A.separates] with y hy hs
    exact hs x x (hy x).1
  have hk : lin k x = 0 := he.fderiv_eq.trans (fderiv_const_apply _)
  simpa only [hk, zero_apply, add_zero] using P.balance x z


end SmoothDynamics.RankOne.Coarse
