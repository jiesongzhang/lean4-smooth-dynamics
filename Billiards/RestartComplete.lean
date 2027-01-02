module

public import Billiards.RestartDomain
public import Billiards.RestartUniversal

/-!
# Computability of the two tests on encoded inputs

Both tests are recursively enumerable. Every recursively enumerable
predicate admits one and the same injective primitive-recursive reduction
to both. Escape of the head is the complementary test.
-/

@[expose] public section

namespace Billiards.Restart.Universal

open Compiler

variable (U : Universal)

theorem marked_re (n : ℕ) :
    REPred (fun p : Program => ∃ j : ℕ, (U.table.step^[j] (U.start p n)).state = U.mark) :=
  (ComputablePred.halting_problem_re n).of_eq (fun p => U.reaches p n)

theorem periodic_re (n : ℕ) :
    REPred (fun p : Program => ∃ j : ℕ, 0 < j ∧
      U.table.step^[j] (U.start p n) = U.start p n) :=
  (ComputablePred.halting_problem_re n).of_eq (fun p => U.periodic p n)

theorem escape_not_re (n : ℕ) :
    ¬ REPred (fun p : Program => ∀ N k : ℕ, ∃ j : ℕ, k ≤ j ∧
      N < (U.table.step^[j] (U.start p n)).head.natAbs) := by
  intro h
  exact ComputablePred.halting_problem_not_re n
    (h.of_eq fun p => (U.never_halts_iff_escape p n).symm)

theorem complete {X : Type} [Primcodable X] {H : X → Prop} (h : REPred H) :
    ∃ f : X → Program, Primrec f ∧ Function.Injective f ∧ ∀ x : X, ∀ n : ℕ,
      (H x ↔ ∃ j : ℕ, (U.table.step^[j] (U.start (f x) n)).state = U.mark) ∧
      (H x ↔ ∃ j : ℕ, 0 < j ∧ U.table.step^[j] (U.start (f x) n) = U.start (f x) n) := by
  obtain ⟨f, hf, hi, he⟩ := Domain.compile_re h
  exact ⟨f, hf, hi, fun x n => ⟨(he x n).symm.trans (U.reaches _ _),
    (he x n).symm.trans (U.periodic _ _)⟩⟩

end Billiards.Restart.Universal
