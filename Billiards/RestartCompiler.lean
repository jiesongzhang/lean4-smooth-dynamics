module

public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.Computability.Halting

/-!
# One fixed finite-support universal Post–Turing machine

Mathlib compiles partial recursive functions through a code evaluator,
a stack machine, a tape machine, and finally the Post–Turing model.
The program and its finite support below are fixed before the input is
chosen. Its sole input is the standard encoding of a pair (program, number).
-/

@[expose] public section

namespace Billiards.Restart.Compiler

open Turing Encodable

abbrev Program := Nat.Partrec.Code

/-- Numerical graph of the universal evaluator. The definition is precisely
the one used in Mathlib's definition of partial recursiveness. -/
def run (n : ℕ) : Part ℕ :=
  Part.bind (Part.ofOption (decode (α := Program × ℕ) n)) fun a =>
    (Nat.Partrec.Code.eval a.1 a.2).map encode

theorem run_partrec : Partrec run :=
  Partrec.nat_iff.mpr Nat.Partrec.Code.eval_part

theorem run_code (c : Program) (n : ℕ) :
    (run (encode (c, n))).Dom ↔ (Nat.Partrec.Code.eval c n).Dom := by
  unfold run
  rw [encodek, Part.coe_some, Part.bind_some] <;> rfl

theorem exists_evaluator :
    ∃ c : ToPartrec.Code, ∀ p : Program, ∀ n : ℕ,
      (c.eval [encode (p, n)]).Dom ↔ (Nat.Partrec.Code.eval p n).Dom := by
  obtain ⟨c, hc⟩ :=
    ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr run_partrec)
  refine ⟨c, fun p n => ?_⟩
  let v : List.Vector ℕ 1 := ⟨[encode (p,n)], rfl⟩
  change (c.eval v.1).Dom ↔ _
  rw [hc v]
  exact run_code p n

open PartrecToTM2

instance stackFintype : Fintype K' where
  elems := {.main, .rev, .aux, .stack}
  complete := by intro k; cases k <;> simp

abbrev Alphabet := TM2to1.Γ' K' (fun _ => Γ')

/-- A concrete finite input word, independent of the compiler's choice
of an implementation of the universal partial recursive function. -/
def input (p : Program) (n : ℕ) : List Alphabet :=
  TM2to1.trInit (Γ := fun _ : K' => Γ') K'.main (trList [encode (p,n)])

abbrev stackMachine : Λ' → TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ') :=
  PartrecToTM2.tr

/-- A compiled program is given together with an actual finite set of
reachable labels. The ambient label type is allowed to be infinite. -/
theorem finite_universal :
    ∃ (L : Type) (inh : Inhabited L), let _ := inh
    ∃ (M : TM0.Machine Alphabet L) (S : Finset L),
      TM0.Supports M (↑S : Set L) ∧ ∀ p : Program, ∀ n : ℕ,
        (TM0.eval M (input p n)).Dom ↔ (Nat.Partrec.Code.eval p n).Dom := by
  obtain ⟨c, hc⟩ := exists_evaluator
  let _ : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  let S₂ := codeSupp c Cont'.halt
  have H₂ : TM2.Supports stackMachine S₂ := PartrecToTM2.tr_supports c Cont'.halt
  have H₁ := TM2to1.tr_supports stackMachine H₂
  have H₀ := TM1to0.tr_supports (TM2to1.tr stackMachine) H₁
  refine ⟨TM1to0.Λ' (TM2to1.tr stackMachine), inferInstance,
    TM1to0.tr (TM2to1.tr stackMachine), _, H₀, ?_⟩
  intro p n
  rw [TM1to0.tr_eval]
  apply (TM2to1.tr_eval_dom stackMachine K'.main (trList [encode (p,n)])).trans
  let v := [encode (p,n)]
  have initial :
      (TM2.init K'.main (trList v) : TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')) =
        PartrecToTM2.init c v := by
    unfold TM2.init PartrecToTM2.init
    congr 1
    funext k
    cases k <;> rfl
  change (StateTransition.eval (TM2.step stackMachine)
    (TM2.init K'.main (trList v))).Dom ↔ _
  rw [initial, PartrecToTM2.tr_eval]
  exact hc p n

end Billiards.Restart.Compiler
