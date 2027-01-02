import Billiards.Restart

/-!
# Restarting the same computation

The normalized table has states `Option R`. In its domain `none` means the
source state and in its range `none` means the terminal state. A visit to
the terminal state means a *positive* return of the label to `none`.

The construction below doubles the ordinary states, makes the terminal
state observable, and reverses the computation at that mark. Every
transition is a single write followed by one move, including the reversal.
-/

namespace Billiards.Restart

variable {R A : Type}

/-- A forward source or ordinary state, the marked sink, or a backward
state. The backward copy of the sink is the turning state. -/
inductive Phase (R : Type) where
  | entry : Option R → Phase R
  | mark : Phase R
  | back : Option R → Phase R
  deriving DecidableEq

namespace Phase

instance [Finite R] : Finite (Phase R) := by
  let f : Option (Bool × Option R) → Phase R
    | none => mark
    | some (false, q) => entry q
    | some (true, q) => back q
  have hf : Function.Surjective f := by
    intro x
    cases x with
    | entry q => exact ⟨some (false, q), rfl⟩
    | mark => exact ⟨none, rfl⟩
    | back q => exact ⟨some (true, q), rfl⟩
  exact Finite.of_surjective f hf

/-- Range embedding for the forward local permutation. -/
def arrive : Option R → Phase R
  | none => mark
  | some q => entry (some q)

/-- Range embedding for the inverse local permutation. -/
def restored : Option R → Phase R
  | none => entry none
  | some q => back (some q)

/-- Reversal interchanges the two copies and fixes the source. -/
def flip : Phase R → Phase R
  | entry q => restored q
  | mark => back none
  | back q => arrive q

@[simp] theorem flip_arrive (q : Option R) : flip (arrive q) = back q := by
  cases q <;> rfl

@[simp] theorem flip_restored (q : Option R) : flip (restored q) = entry q := by
  cases q <;> rfl

@[simp] theorem flip_flip (q : Phase R) : flip (flip q) = q := by
  cases q <;> simp [flip]

@[simp] theorem arrive_eq_mark (q : Option R) : arrive q = mark ↔ q = none := by
  cases q <;> simp [arrive]

@[simp] theorem arrive_ne_start (q : Option R) : arrive q ≠ entry none := by
  cases q <;> simp [arrive]

end Phase

namespace Table

open Phase

variable (P : Table (Option R) A)

/-- Forward instructions use the pair permutation. Backward instructions
use its inverse, at the cell written at the preceding forward step. -/
def restartPair : Phase R × A → Phase R × A
  | (entry q, a) => (arrive (P.pair (q, a)).1, (P.pair (q, a)).2)
  | (mark, a) => (back none, a)
  | (back q, a) => (restored (P.pair.symm (q, a)).1, (P.pair.symm (q, a)).2)

def flipPair (p : Phase R × A) : Phase R × A := (Phase.flip p.1, p.2)

@[simp] theorem flipPair_flipPair (p : Phase R × A) : flipPair (flipPair p) = p := by
  simp [flipPair]

/-- The local inverse identity, including the two special states. -/
theorem restartPair_reversal (p : Phase R × A) :
    P.restartPair (flipPair (P.restartPair p)) = flipPair p := by
  rcases p with ⟨q, a⟩
  cases q <;> simp [restartPair, flipPair, Phase.flip]

/-- The inverse is obtained by exchanging the copies before and after
one application of the local rule. -/
def restartPerm : Equiv.Perm (Phase R × A) where
  toFun := P.restartPair
  invFun := fun p => flipPair (P.restartPair (flipPair p))
  left_inv p := by rw [P.restartPair_reversal, flipPair_flipPair]
  right_inv p := by rw [P.restartPair_reversal, flipPair_flipPair]

def restartMove : Phase R → ℤ
  | entry none => 0
  | entry (some q) => P.move (some q)
  | mark => P.move none
  | back q => -P.move q

@[simp] theorem restartMove_arrive (q : Option R) :
    P.restartMove (arrive q) = P.move q := by
  cases q <;> rfl

@[simp] theorem restartMove_flip (q : Phase R) :
    P.restartMove (Phase.flip q) = -P.restartMove q := by
  cases q with
  | entry q => cases q <;> simp [Phase.flip, restored, restartMove]
  | mark => simp [Phase.flip, restartMove]
  | back q => simp [Phase.flip, restartMove]

/-- The total restarted transition table. -/
def restart : Table (Phase R) A where
  pair := P.restartPerm
  move := P.restartMove
  unitMove := by
    intro q
    cases q with
    | entry q =>
      cases q with
      | none => simp [restartMove]
      | some r => exact P.unitMove (some r)
    | mark => exact P.unitMove none
    | back q => simpa [restartMove] using P.unitMove q

@[simp] theorem restart_apply (p : Phase R × A) : P.restart.pair p = P.restartPair p := rfl

@[simp] theorem restart_move (q : Phase R) : P.restart.move q = P.restartMove q := rfl

/-- The reversing involution on the configuration space must also correct
the head coordinate. Reversing just the state would read the wrong cell. -/
def mirror (c : Config (Phase R) A) : Config (Phase R) A :=
  ⟨c.tape, Phase.flip c.state, c.head - P.restartMove c.state⟩

@[simp] theorem mirror_mirror (c : Config (Phase R) A) : P.mirror (P.mirror c) = c := by
  cases c
  simp [mirror]

theorem step_mirror_step (c : Config (Phase R) A) :
    P.restart.step (P.mirror (P.restart.step c)) = P.mirror c := by
  have h (p : Phase R × A) :
      P.restartPair (Phase.flip (P.restartPair p).1, (P.restartPair p).2) =
        (Phase.flip p.1, p.2) :=
    P.restartPair_reversal p
  cases c
  simp [step, mirror, h, sub_eq_add_neg]

/-- Cancellation works for every finite orbit segment, even illegal inputs. -/
theorem iterate_mirror_iterate (c : Config (Phase R) A) (n : ℕ) :
    P.restart.step^[n] (P.mirror (P.restart.step^[n] c)) = P.mirror c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      _ = P.restart.step^[n] (P.restart.step (P.mirror (P.restart.step (P.restart.step^[n] c)))) := by
        rw [Function.iterate_succ_apply' P.restart.step n c, Function.iterate_succ_apply]
      _ = _ := by rw [P.step_mirror_step, ih]

theorem mirror_start (c : Config (Phase R) A) (hc : c.state = entry none) :
    P.mirror c = c := by
  rcases c with ⟨t, q, k⟩
  change q = entry none at hc
  subst q
  simp [mirror, Phase.flip, restored, restartMove]

theorem step_mark (c : Config (Phase R) A) (hc : c.state = mark) :
    P.restart.step c = P.mirror c := by
  rcases c with ⟨t, q, k⟩
  change q = mark at hc
  subst q
  simp [step, mirror, restartPair, Phase.flip, restartMove, sub_eq_add_neg]

/-- All visits to the marked state give an exact return on the full tape. -/
theorem return_after_mark (c : Config (Phase R) A) (hc : c.state = entry none)
    (n : ℕ) (hn : (P.restart.step^[n] c).state = mark) :
    P.restart.step^[2 * n + 1] c = c := by
  rw [show 2 * n + 1 = n + (n + 1) by omega, Function.iterate_add_apply,
    Function.iterate_succ_apply' P.restart.step n, P.step_mark _ hn, P.iterate_mirror_iterate,
    P.mirror_start _ hc]

end Table
end Billiards.Restart
