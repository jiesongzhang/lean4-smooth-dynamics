module

public import Billiards.RestartMemory
public import Billiards.RestartEscape

/-!
# Adequacy of finite instruction arrays

Any one-tape machine with finite state set and finite alphabet admits a
single finite array of instructions. A finite initial tape can be rendered
as two finite words, independently of what the machine does. At every
absolute time the interpreted state is the number of the original state.
-/

@[expose] public section

namespace Billiards.Restart.Interpreter

variable {Q A : Type}

/-- Assign numbers to a nonempty finite type, with a specified zero. -/
structure Numbering (z : A) where
  size : ℕ
  code : A → ℕ
  read : ℕ → A
  bound : ∀ a, code a < size
  zero : code z = 0
  inverse : Function.LeftInverse read code

theorem numbering [Finite A] (z : A) : Nonempty (Numbering z) := by
  classical
  let _ := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let i : Fin (Fintype.card A) := ⟨0, lt_of_le_of_lt (Nat.zero_le _) (e z).isLt⟩
  let b := e.trans (Equiv.swap (e z) i)
  refine ⟨⟨Fintype.card A, fun a => (b a).val,
    fun n => if h : n < Fintype.card A then b.symm ⟨n, h⟩ else z, ?_, ?_, ?_⟩⟩
  · exact fun a => (b a).isLt
  · simp [b, i]
  · intro a
    simp [(b a).isLt]

def word {α : Type} (N : ℕ) (f : ℕ → α) : List α := (List.range N).map f

theorem word_get {α : Type} [Inhabited α] {N i : ℕ} (f : ℕ → α) (h : i < N) :
    (word N f).getI i = f i := by
  rw [List.getI_eq_getElem _ (by simpa [word] using h)]
  simp [word]

theorem word_out {N i : ℕ} (f : ℕ → ℕ) (h : N ≤ i) :
    (word N f).getI i = 0 :=
  List.getI_eq_default _ (by simpa [word] using h)

def movement (i : ℤ) : ℕ := if i < 0 then 1 else if 0 < i then 2 else 0

theorem movement_correct {i : ℤ} (h : |i| ≤ 1) : delta (movement i) = i := by
  rw [abs_le] at h
  have e : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  rcases e with rfl | rfl | rfl <;> norm_num [movement, delta]

variable {q : Q} {a : A} (s : Numbering q) (b : Numbering a) (M : RawTable Q A)

def instruction (p : Q × A) : Instr :=
  (s.code (M.pair p).1, b.code (M.pair p).2, movement (M.delta p))

def rows : Rules :=
  word s.size fun i => word b.size fun j =>
    instruction s b M (s.read i, b.read j)

theorem rows_get (u : Q) (v : A) :
    entry (rows s b M) (s.code u, b.code v) = instruction s b M (u, v) := by
  change ((rows s b M).getI (s.code u)).getI (b.code v) = _
  unfold rows
  rw [word_get _ (s.bound u), word_get _ (b.bound v), s.inverse u, b.inverse v]

def numbered (c : Config Q A) : Config ℕ ℕ :=
  ⟨fun i => b.code (c.tape i), s.code c.state, c.head⟩

theorem numbered_step (c : Config Q A) :
    (machine (rows s b M)).step (numbered s b c) = numbered s b (M.step c) := by
  let p := (c.state, c.tape c.head)
  let x := entry (rows s b M) (s.code p.1, b.code p.2)
  change Config.mk (write (fun i => b.code (c.tape i)) c.head x.2.1)
    x.1 (c.head + delta x.2.2) = _
  have e : x = instruction s b M p := rows_get s b M p.1 p.2
  rw [e]
  apply Config.same
  · funext i
    by_cases hi : i = c.head <;> simp [numbered, RawTable.step, instruction, p, write, hi]
  · rfl
  · exact congrArg (c.head + ·) (movement_correct (M.unitMove p))

theorem numbered_iterate (c : Config Q A) (n : ℕ) :
    (machine (rows s b M)).step^[n] (numbered s b c) = numbered s b (M.step^[n] c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, numbered_step]

/-- The two input words use only the finite window surrounding the head. -/
theorem render (c : Config Q A) (hc : c.finiteTape a) :
    ∃ m : Memory, Tracks (numbered s b c) m := by
  obtain ⟨N, hN⟩ := hc
  let D := N + c.head.natAbs + 1
  let L := fun j : ℕ => b.code (c.tape (c.head - (j : ℤ) - 1))
  let R := fun j : ℕ => b.code (c.tape (c.head + (j : ℤ)))
  refine ⟨(s.code c.state, word D L, word D R), rfl, ?_, ?_⟩
  · intro j
    change L j = (word D L).getI j
    rcases lt_or_ge j D with h | h
    · exact (word_get _ h).symm
    rw [word_out _ h]
    unfold D at h
    unfold L
    rw [hN _ (by omega), b.zero]
  · intro j
    change R j = (word D R).getI j
    rcases lt_or_ge j D with h | h
    · exact (word_get _ h).symm
    rw [word_out _ h]
    unfold D at h
    unfold R
    rw [hN _ (by omega), b.zero]

/-- The same instructions, the same numbering and the same designated
state work for every finitely supported input. -/
theorem represent [Finite Q] [Finite A] (blank : A) (target : Q) :
    ∃ r : Rules, ∃ t : ℕ, ∀ c : Config Q A, c.finiteTape blank →
      ∃ m : Memory, ∀ j : ℕ, ((machine r).step^[j] (initial m)).state = t ↔
        (M.step^[j] c).state = target := by
  obtain ⟨u⟩ := numbering target
  obtain ⟨v⟩ := numbering blank
  refine ⟨rows u v M, u.code target, fun c hc => ?_⟩
  obtain ⟨m, hm⟩ := render u v c hc
  refine ⟨m, fun j => ?_⟩
  let r := rows u v M
  rw [((initial_tracks m).iterate r j).state, ← (hm.iterate r j).state]
  unfold r
  rw [numbered_iterate]
  exact u.inverse.injective.eq_iff

end Billiards.Restart.Interpreter
