module

public import Billiards.RestartInterpreter
public import Billiards.RestartLocal

/-!
# From finite instruction arrays to the absolute tape

The interpreter stores two lists and forgets the head position. Its
simulation relation retains equality of the state and equality of every
tape symbol relative to the moving head, at every time.
-/

@[expose] public section

namespace Billiards.Restart.Interpreter

def delta (d : ℕ) : ℤ := if d = 1 then -1 else if d = 2 then 1 else 0

def entry (r : Rules) (p : ℕ × ℕ) : Instr := (r.getI p.1).getI p.2

def machine (r : Rules) : RawTable ℕ ℕ where
  pair p := ((entry r p).1, (entry r p).2.1)
  delta p := delta (entry r p).2.2
  unitMove := by intro p; unfold delta; split_ifs <;> norm_num

def initial (m : Memory) : Config ℕ ℕ :=
  ⟨fun i => match i with
    | Int.ofNat j => m.2.2.getI j
    | Int.negSucc j => m.2.1.getI j, m.1, 0⟩

structure Tracks (c : Config ℕ ℕ) (m : Memory) : Prop where
  state : c.state = m.1
  left : ∀ j : ℕ, c.tape (c.head - (j : ℤ) - 1) = m.2.1.getI j
  right : ∀ j : ℕ, c.tape (c.head + (j : ℤ)) = m.2.2.getI j

theorem initial_tracks (m : Memory) : Tracks (initial m) m := by
  refine ⟨rfl, ?_, ?_⟩
  · intro j
    rw [show (initial m).head - (j : ℤ) - 1 = Int.negSucc j by
      change (0 : ℤ) - (j : ℤ) - 1 = _
      omega]
    rfl
  · intro j
    rw [show (initial m).head + (j : ℤ) = Int.ofNat j by
      change (0 : ℤ) + (j : ℤ) = _
      exact zero_add (j : ℤ)]
    rfl

theorem tail_getI (l : List ℕ) (j : ℕ) : l.tail.getI j = l.getI (j + 1) := by
  cases l <;> simp [List.getI_cons_succ]

namespace Tracks

variable {c : Config ℕ ℕ} {m : Memory} (h : Tracks c m)
include h

theorem read : c.tape c.head = m.2.2.headI := by
  simpa [List.getI_zero_eq_headI] using h.right 0

theorem afterWrite (x : Instr) :
    Tracks ⟨write c.tape c.head x.2.1, x.1, c.head⟩ (replace x m) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro j
    change write c.tape c.head x.2.1 (c.head - (j : ℤ) - 1) = _
    rw [write_away _ _ _ _ (by omega)]
    exact h.left j
  · rintro (_ | j)
    · simp [replace]
    · change write c.tape c.head x.2.1 (c.head + ((j + 1 : ℕ) : ℤ)) =
        (x.2.1 :: m.2.2.tail).getI (j + 1)
      rw [write_away _ _ _ _ (by omega), List.getI_cons_succ, tail_getI, h.right]

theorem afterLeft :
    Tracks { c with head := c.head - 1 } (m.1, m.2.1.tail, m.2.1.headI :: m.2.2) := by
  refine ⟨h.state, ?_, ?_⟩
  · intro j
    change c.tape (c.head - 1 - (j : ℤ) - 1) = m.2.1.tail.getI j
    rw [tail_getI, show c.head - 1 - (j : ℤ) - 1 =
      c.head - ((j + 1 : ℕ) : ℤ) - 1 by omega, h.left]
  · rintro (_ | j)
    · simpa [List.getI_zero_eq_headI] using h.left 0
    · change c.tape (c.head - 1 + ((j + 1 : ℕ) : ℤ)) =
        (m.2.1.headI :: m.2.2).getI (j + 1)
      rw [List.getI_cons_succ, show c.head - 1 + ((j + 1 : ℕ) : ℤ) =
        c.head + (j : ℤ) by omega, h.right]

theorem afterRight :
    Tracks { c with head := c.head + 1 } (m.1, m.2.2.headI :: m.2.1, m.2.2.tail) := by
  refine ⟨h.state, ?_, ?_⟩
  · rintro (_ | j)
    · simpa using h.read
    · change c.tape (c.head + 1 - ((j + 1 : ℕ) : ℤ) - 1) =
        (m.2.2.headI :: m.2.1).getI (j + 1)
      rw [List.getI_cons_succ, show c.head + 1 - ((j + 1 : ℕ) : ℤ) - 1 =
        c.head - (j : ℤ) - 1 by omega, h.left]
  · intro j
    change c.tape (c.head + 1 + (j : ℤ)) = m.2.2.tail.getI j
    rw [tail_getI, show c.head + 1 + (j : ℤ) =
      c.head + ((j + 1 : ℕ) : ℤ) by omega, h.right]

theorem afterMove (d : ℕ) :
    Tracks { c with head := c.head + delta d } (shift d m) := by
  unfold delta shift
  split_ifs
  · exact h.afterLeft
  · exact h.afterRight
  · simpa using h

theorem next (r : Rules) :
    Tracks ((machine r).step c) (tick r m) := by
  have e : entry r (c.state, c.tape c.head) = lookup r m := by
    rw [h.state, h.read]
    rfl
  change Tracks ⟨write c.tape c.head (entry r (c.state, c.tape c.head)).2.1,
    (entry r (c.state, c.tape c.head)).1,
    c.head + delta (entry r (c.state, c.tape c.head)).2.2⟩ (tick r m)
  rw [e]
  exact (h.afterWrite (lookup r m)).afterMove (lookup r m).2.2

theorem iterate (r : Rules) (j : ℕ) :
    Tracks ((machine r).step^[j] c) ((tick r)^[j] m) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.next r

end Tracks

def Reaches (d : Description) : Prop :=
  ∃ j : ℕ, ((machine d.1).step^[j] (initial d.2.2)).state = d.2.1

theorem reaches_re : REPred Reaches := by
  apply search_part.dom_re.of_eq
  intro d
  apply (search_dom d).trans
  apply exists_congr
  intro j
  rw [((initial_tracks d.2.2).iterate d.1 j).state]

/-- The code produced from a table and input is independent of k. -/
theorem compile_tables :
    ∃ f : Description → Nat.Partrec.Code, Primrec f ∧ Function.Injective f ∧
      ∀ d : Description, ∀ k : ℕ,
      ((f d).eval k).Dom ↔ Reaches d := by
  exact Domain.compile_re reaches_re

end Billiards.Restart.Interpreter
