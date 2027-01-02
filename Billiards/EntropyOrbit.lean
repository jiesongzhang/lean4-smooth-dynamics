module

public import Billiards.EntropyPieces

/-! # Cutting an arbitrary orbit at successive complete returns -/

@[expose] public section

namespace Billiards.Entropy

open Billiards.Restart

variable {Q A : Type} {X : Type*}

def orbitWord (F : X → X) (x : X) (n : ℕ) : List X :=
  (List.range n).map fun i => F^[i] x

@[simp] theorem orbitWord_length (F : X → X) (x : X) (n : ℕ) :
    (orbitWord F x n).length = n := by simp [orbitWord]

theorem orbitWord_add (F : X → X) (x : X) (a b : ℕ) :
    orbitWord F x (a + b) = orbitWord F x a ++ orbitWord F (F^[a] x) b := by
  simp only [orbitWord, List.range_add, List.map_append, List.map_map]
  congr 1
  apply congrArg (fun f : ℕ → X => (List.range b).map f)
  funext i
  simp only [Function.comp_apply]
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem orbitWord_cut (F : X → X) (x : X) {a b n : ℕ} (h : a + b ≤ n) :
    ((orbitWord F x n).drop a).take b = orbitWord F (F^[a] x) b := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, orbitWord_length]
    omega
  · intro i hi hj
    simp only [List.getElem_take, List.getElem_drop, orbitWord, List.getElem_map,
      List.getElem_range]
    rw [Nat.add_comm, Function.iterate_add_apply]

theorem orbitWord_close [MetricSpace X] {F : X → X} {x y : X} {n : ℕ} {ε : ℝ}
    (h : List.Forall₂ (fun a b => dist a b < ε) (orbitWord F x n) (orbitWord F y n))
    (i : ℕ) (hi : i < n) : dist (F^[i] x) (F^[i] y) < ε := by
  have hx : i < (orbitWord F x n).length := by simpa using hi
  have hy : i < (orbitWord F y n).length := by simpa using hi
  simpa [orbitWord] using h.get hx hy

theorem complete_front (T : Table Q A) (B : Config Q A → List X)
    (c : Config Q A) (l : ℕ) :
    complete T B c (l+1) = B c ++ complete T B (T.step c) l := by
  induction l with
  | zero => simp [complete]
  | succ l ih =>
    rw [complete, ih, complete, Function.iterate_succ_apply,
      List.append_assoc]

/-- The section here is the first collision of a computational step.
The register projection is not assumed injective in the counting argument. -/
structure ReturnData (T : Table Q A) (F : X → X) where
  entry : Config Q A → X
  duration : Config Q A → ℕ
  cost : ∀ c, weight c.head ≤ duration c
  next : ∀ c, F^[duration c] (entry c) = entry (T.step c)

namespace ReturnData

variable {T : Table Q A} {F : X → X} (D : ReturnData T F)

def block (c : Config Q A) : List X := orbitWord F (D.entry c) (D.duration c)

@[simp] theorem block_length (c : Config Q A) : (D.block c).length = D.duration c :=
  orbitWord_length _ _ _

theorem block_cost (c : Config Q A) : weight c.head ≤ (D.block c).length := by
  rw [D.block_length]
  exact D.cost c

theorem positive (c : Config Q A) : 0 < D.duration c := (weight_pos _).trans_le (D.cost c)

/-- All collisions on coded trajectories, including intermediate collisions. -/
def coded : Set X :=
  {x | ∃ c i, i < D.duration c ∧ x = F^[i] (D.entry c)}

theorem block_mem (c : Config Q A) (x : X) (hx : x ∈ D.block c) : x ∈ D.coded := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact ⟨c, i, List.mem_range.mp hi, rfl⟩

theorem entry_mem (c : Config Q A) : D.entry c ∈ D.coded :=
  ⟨c, 0, D.positive c, rfl⟩

theorem invariant : Set.MapsTo F D.coded D.coded := by
  rintro x ⟨c, i, hi, rfl⟩
  rw [← Function.iterate_succ_apply' F]
  by_cases h : i + 1 = D.duration c
  · rw [show i.succ = D.duration c from h, D.next]
    exact D.entry_mem _
  · exact ⟨c, i+1, by omega, rfl⟩

/-- At a block boundary we need only a terminal fragment. -/
theorem from_entry (n : ℕ) (c : Config Q A) :
    ∃ (l : ℕ) (p : Piece Q A),
      orbitWord F (D.entry c) n = complete T D.block c l ++ p.word D.block := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases h : n ≤ D.duration c
    · refine ⟨0, ⟨c, 0, n⟩, ?_⟩
      have cut := orbitWord_cut F (D.entry c)
        (show 0 + n ≤ D.duration c by omega)
      simpa [complete, Piece.word, block] using cut.symm
    · have pos := D.positive c
      obtain ⟨l, p, hp⟩ := ih (n - D.duration c) (by omega) (T.step c)
      refine ⟨l+1, p, ?_⟩
      conv_lhs => rw [show n = D.duration c + (n - D.duration c) by omega]
      rw [orbitWord_add, D.next, hp, complete_front, List.append_assoc]
      rfl

/-- A general collision string has two end fragments and a (possibly empty)
string of complete blocks. This includes strings contained in a single block. -/
theorem decompose (x : X) (hx : x ∈ D.coded) (n : ℕ) :
    ∃ (p q : Piece Q A) (c : Config Q A) (l : ℕ),
      orbitWord F x n = p.word D.block ++ complete T D.block c l ++ q.word D.block := by
  obtain ⟨c, i, hi, rfl⟩ := hx
  by_cases h : i + n ≤ D.duration c
  · refine ⟨⟨c, i, n⟩, ⟨c, 0, 0⟩, c, 0, ?_⟩
    simpa [complete, Piece.word, block] using (orbitWord_cut F (D.entry c) h).symm
  · let a := D.duration c - i
    have ha : i + a = D.duration c := by unfold a; omega
    have cut := orbitWord_cut F (D.entry c) ha.le
    have next : F^[a] (F^[i] (D.entry c)) = D.entry (T.step c) := by
      rw [← Function.iterate_add_apply, Nat.add_comm, ha, D.next]
    obtain ⟨l, q, hq⟩ := D.from_entry (n - a) (T.step c)
    refine ⟨⟨c, i, a⟩, q, T.step c, l, ?_⟩
    conv_lhs => rw [show n = a + (n - a) by omega]
    rw [orbitWord_add, next, hq, ← cut, List.append_assoc]
    rfl

end ReturnData
end Billiards.Entropy
