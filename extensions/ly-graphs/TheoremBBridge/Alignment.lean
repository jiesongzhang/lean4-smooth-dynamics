import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Aligning two finite spectra

The master list has positive rates in strictly decreasing order,
numbered from one. Each positive rate in the second spectrum must
occur in the master list. If a rate is absent from the second
spectrum its current level is repeated, including level zero.
-/

open Set

namespace InvariantGraphs

noncomputable section

namespace SpectralOrder

variable {k q r : ℕ} {lam : Fin k → ℝ} {χ : ℕ → ℝ}

/-- Positive part of a tangent spectrum in the indexing convention
of the entropy flag. Only the entries from one to the length are used. -/
def speed (lam : Fin k → ℝ) (i : ℕ) : ℝ :=
  if h : i - 1 < k then lam ⟨i - 1, h⟩ else 0

@[simp] theorem speed_succ (lam : Fin k → ℝ) (i : ℕ) (hi : i < k) :
    speed lam (i+1) = lam ⟨i, hi⟩ := by
  simp only [speed, Nat.add_sub_cancel, dite_eq_left hi]

theorem speed_pos (hlen : q ≤ k) (hp : ∀ j, 0 < lam j ↔ j.val < q)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ q) : 0 < speed lam i := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  rw [speed_succ lam n (by omega)]
  exact (hp _).mpr hi'

theorem speed_dec (hlen : q ≤ k) (h : StrictAnti lam) (i : ℕ) (hi : 1 ≤ i) (hi' : i < q) :
    speed lam (i+1) < speed lam i := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  rw [speed_succ lam (n+1) (by omega), speed_succ lam n (by omega)]
  exact h (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))

private theorem prefix_exists (h : StrictAnti lam) (t : ℝ) :
    ∃ n : ℕ, n ≤ k ∧ ∀ j, j.val < n ↔ t ≤ lam j := by
  classical
  let s := Finset.univ.filter fun j => lam j < t
  by_cases he : s.Nonempty
  · let j := s.min' he
    refine ⟨j.val, j.isLt.le, fun i => ⟨fun hi => le_of_not_gt fun hit => ?_, ?_⟩⟩
    · have hi' : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩
      exact (not_le_of_gt (show i < j from hi)) (s.min'_le i hi')
    · intro hi
      have hj : lam j < t := (Finset.mem_filter.mp (s.min'_mem he)).2
      exact show i < j from lt_of_not_ge fun hji => hi.not_gt ((h.antitone hji).trans_lt hj)
  · exact ⟨k, le_rfl, fun i => iff_of_true i.isLt (le_of_not_gt fun hit =>
      he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩⟩)⟩

/-- The number of base exponents reached at the specified upper level. -/
def index (h : StrictAnti lam) (χ : ℕ → ℝ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else (prefix_exists h (χ i)).choose

@[simp] theorem index_zero (h : StrictAnti lam) (χ : ℕ → ℝ) : index h χ 0 = 0 := by
  simp [index]

theorem index_le (h : StrictAnti lam) (χ : ℕ → ℝ) (i : ℕ) : index h χ i ≤ k := by
  unfold index
  split
  · exact Nat.zero_le _
  · exact (prefix_exists h (χ i)).choose_spec.1

theorem index_spec (h : StrictAnti lam) (χ : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (j : Fin k) :
    j.val < index h χ i ↔ χ i ≤ lam j := by
  rw [index, ite_eq_right (Nat.ne_of_gt hi)]
  exact (prefix_exists h (χ i)).choose_spec.2 j

/-- Identify the base rate that is currently visible. In the initial
empty run every base rate is strictly below the master rate. -/
theorem index_cases (h : StrictAnti lam) (χ : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    (index h χ i = 0 ∧ ∀ j, lam j < χ i) ∨
      ∃ j : Fin k, index h χ i = j.val + 1 ∧ IsLeast (range lam ∩ Ici (χ i)) (lam j) := by
  by_cases hz : index h χ i = 0
  · exact Or.inl ⟨hz, fun j => lt_of_not_ge fun hj => by
      have := (index_spec h χ hi j).mpr hj
      omega⟩
  have hb := index_le h χ i
  let j : Fin k := ⟨index h χ i - 1, by omega⟩
  have hj : index h χ i = j.val + 1 := by simp only [j]; omega
  right
  refine ⟨j, hj, ⟨mem_range_self _, (index_spec h χ hi j).mp (by omega)⟩, ?_⟩
  rintro _ ⟨⟨l, rfl⟩, hl⟩
  have := (index_spec h χ hi l).mpr hl
  exact h.antitone (Fin.le_def.mpr (by omega))

/-- A positive base rate cannot lie strictly between consecutive
master levels. -/
structure Aligns (lam : Fin k → ℝ) (r q : ℕ) (χ : ℕ → ℝ) : Prop where
  strict : StrictAnti lam
  length : r ≤ k
  positive : ∀ j, 0 < lam j ↔ j.val < r
  pos : ∀ i, 1 ≤ i → i ≤ q → 0 < χ i
  dec : ∀ i, 1 ≤ i → i < q → χ (i+1) < χ i
  occurs : ∀ j, 0 < lam j → ∃ i, 1 ≤ i ∧ i ≤ q ∧ χ i = lam j

namespace Aligns

variable (H : Aligns lam r q χ)
include H

theorem anti {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ q) : χ j ≤ χ i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (H.dec j (hi.trans hij) hj).le.trans (ih (by omega))

theorem bound {i : ℕ} (hi : i ≤ q) : index H.strict χ i ≤ r := by
  by_cases hi' : i = 0
  · simp [hi']
  have hl := index_le H.strict χ i
  by_contra! h
  let j : Fin k := ⟨r, h.trans_le hl⟩
  have hp := (H.positive j).mp ((H.pos i (by omega) hi).trans_le
    ((index_spec H.strict χ (by omega : 1 ≤ i) j).mp h))
  exact (Nat.lt_irrefl r) hp

theorem last : index H.strict χ q = r := by
  refine le_antisymm (H.bound le_rfl) (le_of_not_gt fun h => ?_)
  let j : Fin k := ⟨index H.strict χ q, h.trans_le H.length⟩
  obtain ⟨i, hi, hiq, he⟩ := H.occurs j ((H.positive j).mpr h)
  exact Nat.lt_irrefl _ ((index_spec H.strict χ (hi.trans hiq) j).mpr
    ((H.anti hi hiq le_rfl).trans_eq he))

theorem step (n : ℕ) (hn : n < q) :
    index H.strict χ (n+1) = index H.strict χ n ∨
      (index H.strict χ (n+1) = index H.strict χ n + 1 ∧
        ∃ j : Fin k, j.val = index H.strict χ n ∧ χ (n+1) = lam j) := by
  have hle : index H.strict χ n ≤ index H.strict χ (n+1) := by
    by_cases hz : n = 0
    · simp [hz]
    by_contra! h
    let j : Fin k := ⟨_, h.trans_le (index_le H.strict χ n)⟩
    have hχ := (index_spec H.strict χ (by omega : 1 ≤ n) j).mp h
    exact Nat.lt_irrefl _ ((index_spec H.strict χ (Nat.succ_pos n) j).mpr
      ((H.dec n (by omega) hn).le.trans hχ))
  rcases hle.eq_or_lt with he | hlt
  · exact Or.inl he.symm
  right
  let j : Fin k := ⟨_, hlt.trans_le (index_le H.strict χ (n+1))⟩
  have hχ := (index_spec H.strict χ (Nat.succ_pos n) j).mp hlt
  obtain ⟨i, hi, hiq, he⟩ := H.occurs j ((H.pos _ (Nat.succ_pos n) hn).trans_le hχ)
  have hni : n < i := lt_of_not_ge fun h => Nat.lt_irrefl _
    ((index_spec H.strict χ (hi.trans h) j).mpr ((H.anti hi h hn.le).trans_eq he))
  have heq : χ (n+1) = lam j := le_antisymm hχ
    (he.symm.trans_le (H.anti (Nat.succ_pos n) hni hiq))
  refine ⟨le_antisymm ?_ hlt, j, rfl, heq⟩
  by_contra! h
  let l : Fin k := ⟨_, h.trans_le (index_le H.strict χ (n+1))⟩
  exact (H.strict (show j < l from Nat.lt_succ_self _)).not_ge
    (heq.symm.trans_le ((index_spec H.strict χ (Nat.succ_pos n) l).mp h))

end Aligns
end SpectralOrder
end
end InvariantGraphs
