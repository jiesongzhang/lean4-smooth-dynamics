module

public import Billiards.RestartUniversal
public import Billiards.RestartInput

/-!
# Effective universal input

One and the same machine realizes all programs. In addition to exact
simulation, it admits a computable support bound and computable lookup of
any numeric coding of a symbol. The latter is in the cell order used by
the launch height.
-/

@[expose] public section

namespace Billiards.Restart

open Compiler

/-- Both the program and its input may vary, with primitive-recursive
bounds. No formal computability structure on the state type is needed. -/
theorem exists_readable_universal :
    ∃ U : Universal,
      (∃ G : U.A → Alphabet, ∀ p n k, G (U.tape p n k) = Post.work (input p n) k) ∧
      ∃ B : Program × ℕ → ℕ, Primrec B ∧
      (∀ p n (k : ℤ), B (p, n) < k.natAbs → U.tape p n k = U.blank) ∧
      (∀ f : U.A → ℕ, Primrec (fun x : (Program × ℕ) × ℕ =>
        f (U.tape x.1.1 x.1.2 (Coding.cell x.2)))) := by
  obtain ⟨U, F, hblank, ⟨G, hg⟩, hf⟩ := exists_with_reader
  refine ⟨U, ⟨G, ?_⟩, fun x => Compiler.bound x.1 x.2, bound_pair_prim, ?_, ?_⟩
  · intro p n k
    rw [hf, hg]
  · intro p n k hk
    have hk' : k ≠ 2 := by
      change (input p n).length + 2 < k.natAbs at hk
      rintro rfl
      omega
    rw [hf, work_outside p n k hk]
    simpa [hk'] using hblank
  · intro f
    have h := symbol_pair_prim (fun a b => f (F a b))
    exact h.of_eq (fun x => congrArg f (hf x.1.1 x.1.2 (Coding.cell x.2)).symm)

theorem exists_primitive_universal :
    ∃ U : Universal, ∃ B : Program × ℕ → ℕ, Primrec B ∧
      (∀ p n (k : ℤ), B (p, n) < k.natAbs → U.tape p n k = U.blank) ∧
      (∀ f : U.A → ℕ, Primrec (fun x : (Program × ℕ) × ℕ =>
        f (U.tape x.1.1 x.1.2 (Coding.cell x.2)))) := by
  obtain ⟨U, _, H⟩ := exists_readable_universal
  exact ⟨U, H⟩

/-- Specialization for a fixed numerical input and a varying program. -/
theorem exists_effective_universal :
    ∃ U : Universal, ∃ bound : Program → ℕ → ℕ, ∀ n : ℕ,
      Computable (fun p => bound p n) ∧
      (∀ p (k : ℤ), bound p n < k.natAbs → U.tape p n k = U.blank) ∧
      (∀ f : U.A → ℕ, Computable (fun x : Program × ℕ =>
        f (U.tape x.1 n (Coding.cell x.2)))) := by
  obtain ⟨U, B, hB, hfinite, hlookup⟩ := exists_primitive_universal
  refine ⟨U, fun p n => B (p, n), fun n => ⟨?_, fun p => hfinite p n, ?_⟩⟩
  · have z : Primrec (fun p : Program => (p, n)) := Primrec.pair Primrec.id (Primrec.const n)
    exact (hB.comp z).to_comp
  · intro f
    have z : Primrec (fun x : Program × ℕ => ((x.1, n), x.2)) :=
      Primrec.pair (Primrec.pair Primrec.fst (Primrec.const n)) Primrec.snd
    exact ((hlookup f).comp z).to_comp

end Billiards.Restart
