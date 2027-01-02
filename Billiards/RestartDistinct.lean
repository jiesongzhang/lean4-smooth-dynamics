module

public import Billiards.RestartEffective

/-!
# Injectivity of the universal input

Even programs with identical behavior are represented by distinct tapes.
The binary word is canonical. It is read without ambiguity from the work
track because none of its symbols represents a blank tape cell.
-/

@[expose] public section

namespace Billiards.Restart

namespace Compiler

open Turing PartrecToTM2 Encodable

theorem pos_nonempty (a : PosNum) : trPosNum a ≠ [] := by
  cases a <;> simp [trPosNum]

theorem pos_injective : Function.Injective trPosNum := by
  intro x
  induction x with
  | one =>
    intro y
    cases y with
    | one => exact fun _ => rfl
    | bit0 _ => simp [trPosNum]
    | bit1 a => simp [trPosNum, (pos_nonempty a).symm]
  | bit0 a ih =>
    intro y
    cases y <;> simp [trPosNum]
    exact fun e => ih e
  | bit1 a ih =>
    intro y
    cases y <;> simp [trPosNum, pos_nonempty]
    exact fun e => ih e

theorem num_injective : Function.Injective trNum := by
  rintro (_ | a) (_ | b)
  · exact fun _ => rfl
  · simp [trNum, (pos_nonempty b).symm]
  · simp [trNum, pos_nonempty]
  · simp [trNum, pos_injective.eq_iff]

theorem nat_injective : Function.Injective trNat := by
  intro x y h
  have e : (x : Num) = (y : Num) := num_injective h
  simpa only [Num.to_of_nat] using congrArg (fun z : Num => (z : ℕ)) e

def mainSymbol (x : Alphabet) : Option Γ' := x.2 K'.main

@[simp] theorem mainSymbol_onMain (b : Bool) (a : Γ') :
    mainSymbol (onMain b a) = some a := by simp [mainSymbol, onMain]

theorem onMain_ne_blank (b : Bool) (a : Γ') : onMain b a ≠ default := by
  intro h
  have e : some a = (none : Option Γ') := (mainSymbol_onMain b a).symm.trans
    (congrArg mainSymbol h)
  contradiction

theorem nonblank (p : Program) (n : ℕ) (a : Alphabet) (h : a ∈ input p n) :
    a ≠ default := by
  rw [input_eq, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨b, _, rfl⟩
  · exact onMain_ne_blank _ _
  · exact onMain_ne_blank _ _

def unpack (l : List Alphabet) : List Γ' :=
  (l.tail.map fun a => (mainSymbol a).getD Γ'.cons).reverse

theorem unpack_input (p : Program) (n : ℕ) :
    unpack (input p n) = trNat (encode (p, n)) := by
  simp [unpack, input_eq, List.map_map, Function.comp_def]

theorem input_injective : Function.Injective (fun x : Program × ℕ => input x.1 x.2) := by
  intro x y h
  apply Encodable.encode_injective
  apply nat_injective
  exact (unpack_input x.1 x.2).symm.trans ((congrArg unpack h).trans (unpack_input y.1 y.2))

theorem equal_words {α : Type} [Inhabited α] (l r : List α)
    (hl : ∀ a ∈ l, a ≠ default) (hr : ∀ a ∈ r, a ≠ default)
    (h : ∀ j, l.getI j = r.getI j) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons a t => exact (hr a (by simp) (h 0).symm).elim
  | cons a t ih =>
    cases r with
    | nil => exact (hl a (by simp) (h 0)).elim
    | cons b s =>
      have e : a = b := h 0
      have e' := ih s (fun c hc => hl c (List.mem_cons_of_mem _ hc))
        (fun c hc => hr c (List.mem_cons_of_mem _ hc)) (fun j => h (j + 1))
      rw [e, e']

theorem work_injective :
    Function.Injective (fun x : Program × ℕ => Post.work (input x.1 x.2)) := by
  intro x y h
  apply input_injective
  apply equal_words _ _ (nonblank _ _) (nonblank _ _)
  intro j
  rw [← work_nat, ← work_nat]
  exact congrFun h _

end Compiler

open Compiler

/-- The tape map can be required to be one-to-one on the full set of
pairs, simultaneously with primitive-recursive support and lookup. -/
theorem exists_injective_universal :
    ∃ U : Universal, Function.Injective (fun x : Program × ℕ => U.tape x.1 x.2) ∧
      ∃ B : Program × ℕ → ℕ, Primrec B ∧
      (∀ p n (k : ℤ), B (p, n) < k.natAbs → U.tape p n k = U.blank) ∧
      (∀ f : U.A → ℕ, Primrec (fun x : (Program × ℕ) × ℕ =>
        f (U.tape x.1.1 x.1.2 (Coding.cell x.2)))) := by
  obtain ⟨U, ⟨G, hg⟩, H⟩ := exists_readable_universal
  refine ⟨U, ?_, H⟩
  intro x y h
  apply work_injective
  funext i
  exact (hg x.1 x.2 i).symm.trans ((congrArg G (congrFun h i)).trans (hg y.1 y.2 i))

end Billiards.Restart
