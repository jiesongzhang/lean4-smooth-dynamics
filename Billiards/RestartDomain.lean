module

public import Mathlib.Computability.Halting

/-!
# Partial-recursive domains with a fixed numerical argument

Encode all data into the program. The specialization is injective and
primitive recursive. It works for all types with primitive-recursive
encodings, in particular for finite table descriptions.
-/

@[expose] public section

namespace Billiards.Restart.Domain

open Encodable
open Nat.Partrec (Code)

variable {X Y : Type} [Primcodable X] [Primcodable Y]

theorem evaluator {g : X →. Y} (hg : Partrec g) :
    ∃ p : Code, ∀ x : X, (p.eval (encode x)).Dom ↔ (g x).Dom := by
  obtain ⟨p, hp⟩ := Code.exists_code.mp hg
  refine ⟨p, fun x => ?_⟩
  rw [hp]
  change (Part.bind (Part.ofOption (decode (α := X) (encode x)))
    (fun z => (g z).map encode)).Dom ↔ _
  rw [encodek, Part.coe_some, Part.bind_some]
  rfl

def specialize (p : Code) (x : X) : Code := p.comp (Code.const (encode x))

theorem specialize_prim (p : Code) : Primrec (specialize (X := X) p) :=
  Code.primrec₂_comp.comp (Primrec.const p) (Code.primrec_const.comp Primrec.encode)

theorem specialize_injective (p : Code) : Function.Injective (specialize (X := X) p) := by
  intro x y h
  exact Encodable.encode_injective (Code.const_inj (Code.comp.inj h).2)

theorem eval_specialize (p : Code) (x : X) (k : ℕ) :
    (specialize p x).eval k = p.eval (encode x) := by
  change Part.bind ((Code.const (encode x)).eval k) (fun n => p.eval n) = _
  rw [Code.eval_const]
  exact Part.bind_some (encode x) (fun n => p.eval n)

theorem compile {g : X →. Y} (hg : Partrec g) :
    ∃ f : X → Code, Primrec f ∧ Function.Injective f ∧
      ∀ x : X, ∀ k : ℕ, ((f x).eval k).Dom ↔ (g x).Dom := by
  obtain ⟨p, hp⟩ := evaluator hg
  refine ⟨specialize p, specialize_prim p, specialize_injective p, fun x k => ?_⟩
  rw [eval_specialize]
  exact hp x

theorem compile_re {H : X → Prop} (h : REPred H) :
    ∃ f : X → Code, Primrec f ∧ Function.Injective f ∧
      ∀ x : X, ∀ k : ℕ, ((f x).eval k).Dom ↔ H x := by
  unfold REPred at h
  obtain ⟨f, hf, hi, he⟩ := compile h
  refine ⟨f, hf, hi, fun x k => (he x k).trans ?_⟩
  exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, trivial⟩⟩

end Billiards.Restart.Domain
