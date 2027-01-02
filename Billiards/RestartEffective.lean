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

theorem exists_effective_universal :
    ∃ U : Universal, ∃ bound : Program → ℕ → ℕ, ∀ n : ℕ,
      Computable (fun p => bound p n) ∧
      (∀ p (k : ℤ), bound p n < k.natAbs → U.tape p n k = U.blank) ∧
      (∀ f : U.A → ℕ, Computable (fun x : Program × ℕ =>
        f (U.tape x.1 n (Coding.cell x.2)))) := by
  obtain ⟨U, F, hblank, hf⟩ := exists_explicit
  refine ⟨U, Compiler.bound, fun n => ⟨(bound_prim n).to_comp, ?_, ?_⟩⟩
  · intro p k hk
    have hk' : k ≠ 2 := by
      unfold Compiler.bound at hk
      rintro rfl
      omega
    rw [hf, work_outside p n k hk]
    simpa [hk'] using hblank
  · intro f
    have h := symbol_prim n (fun a b => f (F a b))
    exact (h.of_eq (fun x => congrArg f (hf x.1 n (Coding.cell x.2)).symm)).to_comp

end Billiards.Restart
