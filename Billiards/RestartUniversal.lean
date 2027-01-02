module

public import Billiards.RestartCompiler
public import Billiards.RestartPost
public import Billiards.RestartSimulation

/-!
# One fixed reversible universal machine

The same finite input simultaneously tests reachability of a fixed label
and periodicity of the entire configuration. The program parameter is
Mathlib's partial-recursive program code. The barrier is the undecidability
of its universal evaluation predicate, proved in Mathlib.
-/

@[expose] public section

namespace Billiards.Restart

open Compiler

/-- Data for the symbolic subsystem. The machine does not depend on the
program or input. In both tests the initial head is at the origin. -/
structure Universal where
  Q : Type
  A : Type
  finiteQ : Finite Q
  finiteA : Finite A
  table : Table Q A
  blank : A
  source : Q
  mark : Q
  distinct : source ≠ mark
  tape : Program → ℕ → ℤ → A
  finite_input : ∀ p n, (Config.mk (tape p n) source 0).finiteTape blank
  reaches : ∀ p n, (Nat.Partrec.Code.eval p n).Dom ↔
    ∃ j : ℕ, (table.step^[j] ⟨tape p n, source, 0⟩).state = mark
  periodic : ∀ p n, (Nat.Partrec.Code.eval p n).Dom ↔
    ∃ j : ℕ, 0 < j ∧ table.step^[j] ⟨tape p n, source, 0⟩ = ⟨tape p n, source, 0⟩

/-- The work track depends on the program and input solely through the
finite word from the stack-machine compiler. No run of that program is
used to form this tape. -/
def compiledTape (S : Type) (p : Program) (n : ℕ) : ℤ → History.Glyph S Alphabet :=
  History.clean (Post.work (input p n)) History.emptyLog

theorem exists_with_reader :
    ∃ U : Universal, ∃ F : Alphabet → Bool → U.A,
      F default false = U.blank ∧ (∃ G : U.A → Alphabet, ∀ a b, G (F a b) = a) ∧
      ∀ p n k,
        U.tape p n k = F (Post.work (input p n) k) (decide (k = 2)) := by
  obtain ⟨L, inh, H⟩ := Compiler.finite_universal
  let _ : Inhabited L := inh
  obtain ⟨M, S, ss, ev⟩ := H
  let V := Post.absolute M (S := S) ss.1
  obtain ⟨T, sim⟩ := History.reversible_simulator V
  have raw (p : Program) (n : ℕ) :
      (Nat.Partrec.Code.eval p n).Dom ↔ History.halts V (Post.work (input p n)) :=
    (ev p n).symm.trans (Post.absolute_halts M ss _)
  refine ⟨{
    Q := Phase (History.Control ↥S Alphabet)
    A := History.Glyph ↥S Alphabet
    finiteQ := inferInstance
    finiteA := inferInstance
    table := T
    blank := (default, some none, false)
    source := Phase.entry none
    mark := Phase.mark
    distinct := by simp
    tape := compiledTape ↥S
    finite_input := ?_
    reaches := ?_
    periodic := ?_
  }, ?_⟩
  · intro p n
    exact History.finite_starts (Q := ↥S) (Post.work (input p n)) default
      (Post.work_finite _ none 0)
  · intro p n
    exact (raw p n).trans (sim _).1
  · intro p n
    exact (raw p n).trans (sim _).2

  · refine ⟨fun a b => (a, if b then none else some none, false), rfl,
      ⟨Prod.fst, fun _ _ => rfl⟩, ?_⟩
    intro p n k
    simp [compiledTape, History.clean, History.emptyLog]

theorem exists_explicit :
    ∃ U : Universal, ∃ F : Alphabet → Bool → U.A,
      F default false = U.blank ∧ ∀ p n k,
        U.tape p n k = F (Post.work (input p n) k) (decide (k = 2)) := by
  obtain ⟨U, F, hb, _, hf⟩ := exists_with_reader
  exact ⟨U, F, hb, hf⟩

theorem exists_universal : Nonempty Universal := by
  obtain ⟨U, _⟩ := exists_explicit
  exact ⟨U⟩

namespace Universal

variable (U : Universal)

def start (p : Program) (n : ℕ) : Config U.Q U.A := ⟨U.tape p n, U.source, 0⟩

theorem mark_iff_period (p : Program) (n : ℕ) :
    (∃ j : ℕ, (U.table.step^[j] (U.start p n)).state = U.mark) ↔
      ∃ j : ℕ, 0 < j ∧ U.table.step^[j] (U.start p n) = U.start p n :=
  (U.reaches p n).symm.trans (U.periodic p n)

theorem never_halts_iff_escape (p : Program) (n : ℕ) :
    ¬ (Nat.Partrec.Code.eval p n).Dom ↔
      ∀ N k : ℕ, ∃ j : ℕ, k ≤ j ∧ N < (U.table.step^[j] (U.start p n)).head.natAbs := by
  let _ := U.finiteQ
  let _ := U.finiteA
  exact (not_congr (U.periodic p n)).trans (U.table.escape_iff_nonperiodic _).symm

theorem mark_not_computable (n : ℕ) :
    ¬ ComputablePred (fun p : Program => ∃ j : ℕ,
      (U.table.step^[j] (U.start p n)).state = U.mark) := by
  intro h
  exact ComputablePred.halting_problem n (h.of_eq (fun p => (U.reaches p n).symm))

theorem periodic_not_computable (n : ℕ) :
    ¬ ComputablePred (fun p : Program => ∃ j : ℕ, 0 < j ∧
      U.table.step^[j] (U.start p n) = U.start p n) := by
  intro h
  exact ComputablePred.halting_problem n (h.of_eq (fun p => (U.periodic p n).symm))

/-- Every partial recursive function has a single program, fixed for all
arguments, whose domain is tested by either of the two orbit properties. -/
theorem realizes_domain {g : ℕ →. ℕ} (hg : Nat.Partrec g) :
    ∃ p : Program, ∀ n : ℕ,
      ((g n).Dom ↔ ∃ j : ℕ, (U.table.step^[j] (U.start p n)).state = U.mark) ∧
      ((g n).Dom ↔ ∃ j : ℕ, 0 < j ∧ U.table.step^[j] (U.start p n) = U.start p n) := by
  obtain ⟨p, rfl⟩ := Nat.Partrec.Code.exists_code.mp hg
  exact ⟨p, fun n => ⟨U.reaches p n, U.periodic p n⟩⟩

end Universal

end Billiards.Restart
