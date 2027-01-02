module

public import Billiards.RestartLocal

/-!
# Local construction of the reversible history recorder

The source and the sink are both denoted by `none`, interpreted on the
domain side and the range side respectively. We first list only valid
operations. Each operation has a distinct input and a distinct output.
A finite permutation-extension lemma produces a normalized, total table
without imposing any conditions on unused input pairs.
-/

@[expose] public section

namespace Billiards.Restart

/-- Match two injective lists of local symbols by a permutation. Each
induction step needs just one transposition, leaving the previously
matched symbols in place. -/
theorem extend_pairs {X Y : Type} [Finite Y] (src dst : X → Y)
    (hs : Function.Injective src) (hd : Function.Injective dst) :
    ∃ e : Equiv.Perm Y, ∀ i, e (src i) = dst i := by
  classical
  let _ : Finite X := Finite.of_injective src hs
  let _ := Fintype.ofFinite X
  have aux : ∀ s : Finset X, ∃ e : Equiv.Perm Y, ∀ i ∈ s, e (src i) = dst i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Equiv.refl _, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨e.trans (Equiv.swap (e (src i)) (dst i)), ?_⟩
      intro j hj
      change Equiv.swap (e (src i)) (dst i) (e (src j)) = dst j
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        exact Equiv.swap_apply_left _ _
      · have hji : j ≠ i := fun hji => hi (hji ▸ h)
        have h₁ : e (src j) ≠ e (src i) := fun eh => hji (hs (e.injective eh))
        have h₂ : e (src j) ≠ dst i := fun eh => hji (hd ((he j h).symm.trans eh))
        rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, he j h]
  obtain ⟨e, he⟩ := aux Finset.univ
  exact ⟨e, fun i => he i (Finset.mem_univ _)⟩

namespace History

variable {Q A : Type}

/-- A record remembers the old state and the symbol overwritten. -/
abbrev Record (Q A : Type) := Option Q × A

/-- `none` is the end marker. `some none` is a blank history cell.
A written record occupies a cell of the form `some (some p)`. -/
abbrev Log (Q A : Type) := Option (Option (Record Q A))

/-- Work symbol, history symbol, and temporary flag. -/
abbrev Glyph (Q A : Type) := A × Log Q A × Bool

inductive Control (Q A : Type) where
  | ordinary : Q → Control Q A
  | flag : Record Q A → Control Q A
  | seek : Record Q A → Control Q A
  | advance : Option Q → Control Q A
  | rewind : Option Q → Control Q A
  deriving Fintype

abbrev State (Q A : Type) := Option (Control Q A)
abbrev Local (Q A : Type) := State Q A × Glyph Q A
abbrev Machine (Q A : Type) := Table (State Q A) (Glyph Q A)
abbrev Point (Q A : Type) := Config (State Q A) (Glyph Q A)

def core (q : Option Q) : State Q A := q.map Control.ordinary

@[simp] theorem core_eq_none (q : Option Q) :
    (core q : State Q A) = none ↔ q = none := by
  cases q <;> simp [core]

/-- Classes of admissible local operations. Every parameter ranges over
a finite alphabet when Q and A are finite. -/
inductive Op (Q A : Type) where
  | exec : Record Q A → Log Q A → Op Q A
  | setFlag : Record Q A → A → Log Q A → Op Q A
  | right : Record Q A → A → Option (Record Q A) → Op Q A
  | save : Record Q A → A → Op Q A
  | putEnd : Option Q → A → Op Q A
  | left : Option Q → A → Option (Record Q A) → Op Q A
  | finish : Option Q → A → Log Q A → Op Q A

open Control

def src : Op Q A → Local Q A
  | .exec p l => (core p.1, p.2, l, false)
  | .setFlag p a l => (some (flag p), a, l, false)
  | .right p a z => (some (seek p), a, some z, false)
  | .save p a => (some (seek p), a, none, false)
  | .putEnd r a => (some (advance r), a, some none, false)
  | .left r a z => (some (rewind r), a, some z, false)
  | .finish r a l => (some (rewind r), a, l, true)

variable (U : RawTable (Option Q) A)

def dst : Op Q A → Local Q A
  | .exec p l => (some (flag p), (U.pair p).2, l, false)
  | .setFlag p a l => (some (seek p), a, l, true)
  | .right p a z => (some (seek p), a, some z, false)
  | .save p a => (some (advance (U.pair p).1), a, some (some p), false)
  | .putEnd r a => (some (rewind r), a, none, false)
  | .left r a z => (some (rewind r), a, some z, false)
  | .finish r a l => (core r, a, l, false)

/-- Recover the operation from the scanned local pair. -/
def readSrc : Local Q A → Option (Op Q A)
  | (none, a, l, false) => some (.exec (none, a) l)
  | (some (.ordinary q), a, l, false) => some (.exec (some q, a) l)
  | (some (.flag p), a, l, false) => some (.setFlag p a l)
  | (some (.seek p), a, some z, false) => some (.right p a z)
  | (some (.seek p), a, none, false) => some (.save p a)
  | (some (.advance r), a, some none, false) => some (.putEnd r a)
  | (some (.rewind r), a, some z, false) => some (.left r a z)
  | (some (.rewind r), a, l, true) => some (.finish r a l)
  | _ => none

/-- Recover the operation from the output. The record and the flag
separate exits from loops and entrances into loops. -/
def readDst : Local Q A → Option (Op Q A)
  | (some (.flag p), _, l, false) => some (.exec p l)
  | (some (.seek p), a, l, true) => some (.setFlag p a l)
  | (some (.seek p), a, some z, false) => some (.right p a z)
  | (some (.advance _), a, some (some p), false) => some (.save p a)
  | (some (.rewind r), a, none, false) => some (.putEnd r a)
  | (some (.rewind r), a, some z, false) => some (.left r a z)
  | (none, a, l, false) => some (.finish none a l)
  | (some (.ordinary q), a, l, false) => some (.finish (some q) a l)
  | _ => none

theorem readSrc_src (op : Op Q A) : readSrc (src op) = some op := by
  cases op with
  | exec p l => rcases p with ⟨_|q, a⟩ <;> rfl
  | finish r a l => cases l <;> rfl
  | _ => rfl

theorem readDst_dst (op : Op Q A) : readDst (dst U op) = some op := by
  cases op with
  | finish r a l => cases r <;> rfl
  | setFlag p a l => cases l <;> rfl
  | _ => rfl

theorem src_injective : Function.Injective (src (Q := Q) (A := A)) := by
  intro i j e
  have h := congrArg readSrc e
  rwa [readSrc_src, readSrc_src, Option.some.injEq] at h

theorem dst_injective : Function.Injective (dst U) := by
  intro i j e
  have h := congrArg readDst e
  rwa [readDst_dst, readDst_dst, Option.some.injEq] at h

def distance : State Q A → ℤ
  | none => 0
  | some (.ordinary _) => 0
  | some (.flag p) => U.delta p
  | some (.seek _) => 1
  | some (.advance _) => 1
  | some (.rewind _) => -1

theorem distance_bound (q : State Q A) : |distance U q| ≤ 1 := by
  cases q with
  | none => simp [distance]
  | some x =>
    cases x with
    | flag p => exact U.unitMove p
    | _ => simp [distance]

@[simp] theorem distance_core (q : Option Q) : distance U (core q) = 0 := by
  cases q <;> rfl

/-- A completion can do anything on unused local inputs consistent with
the local permutation criterion. No arbitrary global bijection is assumed. -/
structure Implements (T : Machine Q A) : Prop where
  localRule : ∀ op, T.pair (src op) = dst U op
  move : ∀ q, T.move q = distance U q

theorem exists_completion [Fintype Q] [Fintype A] :
    ∃ T : Machine Q A, Implements U T := by
  obtain ⟨e, he⟩ := extend_pairs src (dst U) src_injective (dst_injective U)
  exact ⟨⟨e, distance U, distance_bound U⟩, he, fun _ => rfl⟩

end History

end Billiards.Restart
