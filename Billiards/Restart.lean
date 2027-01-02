module

public import Mathlib

/-!
# Reversible one-tape machines and the restart construction

A configuration remembers the absolute head position. A local instruction first
writes a symbol, then moves by an integer of absolute value at most one.
A normalized source-to-sink machine has a bijection of local pairs. We use
`none` for its source on the domain side and its sink on the codomain side.

The restarted machine is total, including on tapes that never arise in the
forward computation. Its time reversal exchanges the two copies of an
ordinary state and backs up by the last move.
-/

@[expose] public section

namespace Billiards.Restart

variable {Q R A : Type}

structure Config (Q A : Type) where
  tape : ℤ → A
  state : Q
  head : ℤ

/-- Change one symbol, retaining the absolute indexing of the tape. -/
def write (t : ℤ → A) (k : ℤ) (a : A) : ℤ → A :=
  fun i => if i = k then a else t i

@[simp] theorem write_here (t : ℤ → A) (k : ℤ) (a : A) :
    write t k a k = a := by simp [write]

@[simp] theorem write_away (t : ℤ → A) (k : ℤ) (a : A) (i : ℤ) (h : i ≠ k) :
    write t k a i = t i := by simp [write, h]

@[simp] theorem write_same (t : ℤ → A) (k : ℤ) :
    write t k (t k) = t := by
  funext i
  by_cases h : i = k <;> simp [write, h]

@[simp] theorem write_restore (t : ℤ → A) (k : ℤ) (a : A) :
    write (write t k a) k (t k) = t := by
  funext i
  by_cases h : i = k <;> simp [write, h]

/-- The move depends only on the destination state. -/
structure Table (Q A : Type) where
  pair : Equiv.Perm (Q × A)
  move : Q → ℤ
  unitMove : ∀ q, |move q| ≤ 1

namespace Table

variable (T : Table Q A)

/-- Write at the old head, then move. -/
def step (c : Config Q A) : Config Q A :=
  let p := T.pair (c.state, c.tape c.head)
  ⟨write c.tape c.head p.2, p.1, c.head + T.move p.1⟩

/-- Back up before reading the symbol to be undone. -/
def previous (c : Config Q A) : Config Q A :=
  let k := c.head - T.move c.state
  let p := T.pair.symm (c.state, c.tape k)
  ⟨write c.tape k p.2, p.1, k⟩

@[simp] theorem previous_step (c : Config Q A) :
    T.previous (T.step c) = c := by
  cases c
  simp [step, previous]

@[simp] theorem step_previous (c : Config Q A) :
    T.step (T.previous c) = c := by
  cases c
  simp [step, previous]

theorem bijective : Function.Bijective T.step :=
  ⟨Function.LeftInverse.injective T.previous_step, Function.RightInverse.surjective T.step_previous⟩

/-- The actual global permutation, on all two-sided tapes. -/
def dynamics : Equiv.Perm (Config Q A) where
  toFun := T.step
  invFun := T.previous
  left_inv := T.previous_step
  right_inv := T.step_previous

theorem move_bound (c : Config Q A) : |(T.step c).head - c.head| ≤ 1 := by
  simpa [step] using T.unitMove (T.pair (c.state, c.tape c.head)).1

theorem unchanged (c : Config Q A) (i : ℤ) (h : i ≠ c.head) :
    (T.step c).tape i = c.tape i := by
  simp [step, h]

end Table

end Billiards.Restart
