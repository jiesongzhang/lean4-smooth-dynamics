module

public import Mathlib.Computability.Halting

/-!
# A uniform interpreter for finite transition tables

A description is just a finite array of instructions, a target label,
and a configuration described by two finite lists. There is no requirement
of reversibility. Looking up an instruction and making a step are primitive
recursive. Minimization searches for the first visit to the target. This
also gives a primitive-recursive compilation of table/input pairs to the
program type used by the universal machine, at any fixed numerical input.
-/

@[expose] public section

namespace Billiards.Restart.Interpreter

open Encodable

/-- The output state, written symbol and movement code (1 left, 2 right). -/
abbrev Instr := ℕ × ℕ × ℕ

/-- A finite array indexed by state and scanned symbol, padded by zeroes. -/
abbrev Rules := List (List Instr)

/-- State, symbols to the left (nearest first), and symbols from the
head to the right. Both lists are implicitly padded with blank zeroes. -/
abbrev Memory := ℕ × List ℕ × List ℕ

abbrev Description := Rules × ℕ × Memory

def lookup (r : Rules) (m : Memory) : Instr :=
  (r.getI m.1).getI m.2.2.headI

def replace (x : Instr) (m : Memory) : Memory :=
  (x.1, m.2.1, x.2.1 :: m.2.2.tail)

def shift (d : ℕ) (m : Memory) : Memory :=
  if d = 1 then (m.1, m.2.1.tail, m.2.1.headI :: m.2.2)
  else if d = 2 then (m.1, m.2.2.headI :: m.2.1, m.2.2.tail)
  else m

def tick (r : Rules) (m : Memory) : Memory :=
  shift (lookup r m).2.2 (replace (lookup r m) m)

theorem lookup_prim : Primrec₂ lookup := by
  have h : Primrec (fun x : Rules × Memory => x.2.2.2.headI) :=
    Primrec.list_headI.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_getI.comp
    (Primrec.list_getI.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) h

theorem replace_prim : Primrec₂ replace := by
  have h : Primrec (fun x : Instr × Memory => x.1.2.1 :: x.2.2.2.tail) :=
    Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_tail.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) h)

theorem shift_prim : Primrec₂ shift := by
  have L : Primrec (fun x : ℕ × Memory => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have R : Primrec (fun x : ℕ × Memory => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have S : Primrec (fun x : ℕ × Memory => x.2.1) := Primrec.fst.comp Primrec.snd
  have h : Primrec (fun x : ℕ × Memory =>
      if x.1 = 1 then (x.2.1, x.2.2.1.tail, x.2.2.1.headI :: x.2.2.2)
      else if x.1 = 2 then (x.2.1, x.2.2.2.headI :: x.2.2.1, x.2.2.2.tail)
      else x.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1))
      (S.pair ((Primrec.list_tail.comp L).pair
        (Primrec.list_cons.comp (Primrec.list_headI.comp L) R)))
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 2))
        (S.pair ((Primrec.list_cons.comp (Primrec.list_headI.comp R) L).pair
          (Primrec.list_tail.comp R))) Primrec.snd)
  exact h

theorem tick_prim : Primrec₂ tick :=
  shift_prim.comp (Primrec.snd.comp (Primrec.snd.comp lookup_prim))
    (replace_prim.comp lookup_prim Primrec.snd)

def test (d : Description) (n : ℕ) : Bool :=
  decide (((tick d.1)^[n] d.2.2).1 = d.2.1)

theorem test_prim : Primrec₂ test := by
  have H : Primrec₂ (fun (z : Description × ℕ) (m : Memory) => tick z.1.1 m) :=
    tick_prim.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have J : Primrec (fun z : Description × ℕ => (tick z.1.1)^[z.2] z.1.2.2) :=
    Primrec.nat_iterate Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) H
  exact Primrec.eq.decide.comp (Primrec.fst.comp J)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))

def search (d : Description) : Part ℕ :=
  Nat.rfind fun n => Part.some (test d n)

theorem search_part : Partrec search :=
  Partrec.rfind test_prim.to_comp.partrec₂

theorem search_dom (d : Description) :
    (search d).Dom ↔ ∃ n : ℕ, ((tick d.1)^[n] d.2.2).1 = d.2.1 := by
  simp [search, Nat.rfind_dom, test]

/-- A single numerical index, independent of the table and input. -/
theorem interpreter :
    ∃ p : Nat.Partrec.Code, ∀ d : Description,
      (p.eval (encode d)).Dom ↔ ∃ n : ℕ, ((tick d.1)^[n] d.2.2).1 = d.2.1 := by
  obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.mp search_part
  refine ⟨p, fun d => ?_⟩
  rw [hp, ← search_dom]
  change (Part.bind (Part.ofOption (decode (α := Description) (encode d)))
    (fun x => (search x).map encode)).Dom ↔ _
  rw [encodek, Part.coe_some, Part.bind_some]
  rfl

/-- Specialize a program to the description before the run starts. -/
theorem compile :
    ∃ f : Description → Nat.Partrec.Code, Primrec f ∧ ∀ d : Description, ∀ k : ℕ,
      ((f d).eval k).Dom ↔ ∃ n : ℕ, ((tick d.1)^[n] d.2.2).1 = d.2.1 := by
  obtain ⟨p, hp⟩ := interpreter
  refine ⟨fun d => p.comp (Nat.Partrec.Code.const (encode d)),
    Nat.Partrec.Code.primrec₂_comp.comp (Primrec.const p)
      (Nat.Partrec.Code.primrec_const.comp Primrec.encode), ?_⟩
  intro d k
  rw [← hp d]
  change (Part.bind ((Nat.Partrec.Code.const (encode d)).eval k) p.eval).Dom ↔ _
  rw [Nat.Partrec.Code.eval_const, Part.bind_some]

end Billiards.Restart.Interpreter
