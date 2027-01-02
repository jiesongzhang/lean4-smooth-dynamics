module

public import Billiards.RestartFinite
public import Billiards.RestartUniversal

/-!
# Universality for ordinary finite-state one-tape machines

A single primitive-recursive transformation of the finite table and
input data suffices. Neither its description nor the numerical argument
of the universal machine depends on a bound on the running time.
-/

@[expose] public section

namespace Billiards.Restart.Universal

open Interpreter

variable (U : Universal)

/-- Uniform compilation from finite instruction arrays, designated states
and finite input words to simultaneous mark and period tests. -/
theorem interprets_tables :
    ∃ f : Description → Compiler.Program, Primrec f ∧ Function.Injective f ∧ ∀ d : Description, ∀ k : ℕ,
      (Reaches d ↔ ∃ j : ℕ, (U.table.step^[j] (U.start (f d) k)).state = U.mark) ∧
      (Reaches d ↔ ∃ j : ℕ, 0 < j ∧ U.table.step^[j] (U.start (f d) k) = U.start (f d) k) := by
  obtain ⟨f, hf, hi, h⟩ := compile_tables
  exact ⟨f, hf, hi, fun d k => ⟨(h d k).symm.trans (U.reaches (f d) k),
    (h d k).symm.trans (U.periodic (f d) k)⟩⟩

/-- The instruction-array representation covers every finite-state,
finite-alphabet deterministic one-tape table. The state sets and alphabet
types themselves do not need to come with any computability structure. -/
theorem simulates_tables :
    ∃ f : Description → Compiler.Program, Primrec f ∧ Function.Injective f ∧
    ∀ {Q A : Type} [Finite Q] [Finite A] (M : RawTable Q A) (blank : A) (target : Q),
      ∃ r : Rules, ∃ t : ℕ, ∀ c : Config Q A, c.finiteTape blank →
        ∃ m : Memory, ∀ k : ℕ, let z := U.start (f (r, t, m)) k;
          ((∃ i : ℕ, (M.step^[i] c).state = target) ↔
            ∃ j : ℕ, (U.table.step^[j] z).state = U.mark) ∧
          ((∃ i : ℕ, (M.step^[i] c).state = target) ↔
            ∃ j : ℕ, 0 < j ∧ U.table.step^[j] z = z) := by
  obtain ⟨f, hf, hi, h⟩ := U.interprets_tables
  refine ⟨f, hf, hi, ?_⟩
  intro Q A _ _ M blank target
  obtain ⟨r, t, hr⟩ := represent M blank target
  refine ⟨r, t, fun c hc => ?_⟩
  obtain ⟨m, hm⟩ := hr c hc
  have e : (∃ i : ℕ, (M.step^[i] c).state = target) ↔ Reaches (r, t, m) :=
    (exists_congr hm).symm
  refine ⟨m, fun k => ?_⟩
  exact ⟨e.trans (h (r, t, m) k).1, e.trans (h (r, t, m) k).2⟩

end Billiards.Restart.Universal
