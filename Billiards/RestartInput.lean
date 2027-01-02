module

public import Billiards.RestartCompiler
public import Billiards.RestartPost
public import Billiards.Digits

/-!
# Primitive-recursive input preparation

The compiler stores the little-endian binary digits of the numerical
program/input pair on its main stack. Incrementing this word, reversing
it and installing the bottom-of-stack symbol are primitive recursive.
Any numerical lookup on the resulting finite alphabet is permitted.
-/

@[expose] public section

namespace Billiards.Restart.Compiler

open Turing PartrecToTM2 Encodable

noncomputable local instance : Primcodable Γ' :=
  Primcodable.ofEquiv _ (Fintype.equivFin Γ')

noncomputable local instance : Primcodable Alphabet :=
  Primcodable.ofEquiv _ (Fintype.equivFin Alphabet)

/-- Binary carry on a least-significant-bit-first word. -/
def carry (l : List Γ') : List Γ' :=
  List.recOn l [Γ'.bit1] fun b tail ih =>
    if b = Γ'.bit1 then Γ'.bit0 :: ih else Γ'.bit1 :: tail

theorem carry_prim : Primrec carry := by
  have h : Primrec (fun x : Γ' × List Γ' × List Γ' =>
      if x.1 = Γ'.bit1 then Γ'.bit0 :: x.2.2 else Γ'.bit1 :: x.2.1) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const _))
      (Primrec.list_cons.comp (Primrec.const _) (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.const _) (Primrec.fst.comp Primrec.snd))
  exact Primrec.list_rec Primrec.id (Primrec.const [Γ'.bit1]) (h.comp₂ Primrec₂.right)

theorem carry_pos (n : PosNum) : trPosNum n.succ = carry (trPosNum n) := by
  induction n with
  | one => rfl
  | bit0 _ _ => rfl
  | bit1 n ih =>
    change Γ'.bit0 :: trPosNum n.succ = Γ'.bit0 :: carry (trPosNum n)
    rw [ih]

theorem carry_nat (n : ℕ) : trNat (n + 1) = carry (trNat n) := by
  simp only [trNat.eq_1, Nat.cast_succ, Num.add_one]
  cases (n : Num) with
  | zero => rfl
  | pos a => exact carry_pos a

theorem trNat_prim : Primrec trNat := by
  have h : Primrec (Nat.rec ([] : List Γ') (fun _ l => carry l)) :=
    Primrec.nat_rec₁ [] (carry_prim.comp₂ Primrec₂.right)
  refine h.of_eq ?_
  intro n
  induction n with
  | zero => exact trNat_zero.symm
  | succ n ih =>
    rw [carry_nat]
    exact congrArg carry ih

def onMain (b : Bool) (a : Γ') : Alphabet :=
  (b, Function.update (fun _ : K' => (none : Option Γ')) K'.main (some a))

theorem input_eq (p : Program) (n : ℕ) :
    input p n =
      onMain true Γ'.cons :: (trNat (encode (p, n))).reverse.map (onMain false) := by
  simp only [input, trList, TM2to1.trInit, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.tail_cons]
  rfl

theorem input_prim :
    Primrec (fun x : Program × ℕ => input x.1 x.2) := by
  have he : Primrec (fun x : Program × ℕ => encode (x.1, x.2)) := Primrec.encode
  have h := Primrec.list_cons.comp (Primrec.const (onMain true Γ'.cons))
    (Primrec.list_map (Primrec.list_reverse.comp (trNat_prim.comp he))
      ((Primrec.dom_finite (onMain false)).comp₂ Primrec₂.right))
  exact h.of_eq (fun x => (input_eq x.1 x.2).symm)

def bound (p : Program) (n : ℕ) : ℕ := (input p n).length + 2

theorem bound_pair_prim : Primrec (fun x : Program × ℕ => bound x.1 x.2) :=
  Primrec.nat_add.comp (Primrec.list_length.comp input_prim) (Primrec.const 2)

theorem bound_prim (n : ℕ) : Primrec (fun p : Program => bound p n) :=
  bound_pair_prim.comp (Primrec.pair Primrec.id (Primrec.const n))

theorem work_nat (l : List Alphabet) (j : ℕ) : Post.work l (j : ℤ) = l.getI j := by
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk l)).nth (j : ℤ) = _
  rw [Tape.mk'_nth_nat, ListBlank.nth_mk]

theorem work_neg (l : List Alphabet) (i : ℤ) (hi : i < 0) : Post.work l i = default := by
  cases i with
  | ofNat n => exact (not_lt_of_ge (Int.natCast_nonneg n) hi).elim
  | negSucc n =>
    change (ListBlank.mk ([] : List Alphabet)).nth n = default
    rw [ListBlank.nth_mk, List.getI_eq_getElem?_getD]
    simp

theorem work_outside (p : Program) (n : ℕ) (k : ℤ) (hk : bound p n < k.natAbs) :
    Post.work (input p n) k = default := by
  cases k with
  | negSucc k => exact work_neg _ _ (by omega)
  | ofNat k =>
    change (input p n).length + 2 < k at hk
    rw [work_nat, List.getI_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

theorem work_prim :
    Primrec (fun x : (Program × ℕ) × ℕ => Post.work (input x.1.1 x.1.2) (Coding.cell x.2)) := by
  have h : Primrec (fun x : (Program × ℕ) × ℕ =>
      if x.2 % 2 = 0 then (input x.1.1 x.1.2).getI (x.2 / 2) else default) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0))
      (Primrec.list_getI.comp (input_prim.comp Primrec.fst)
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      (Primrec.const _)
  refine h.of_eq ?_
  intro x
  unfold Coding.cell
  split
  · exact (work_nat _ _).symm
  · exact (work_neg _ _ (by omega)).symm

/-- Symbol lookups include the marker at absolute cell 2. All output
numerations are allowed and the proof is independent of the state set. -/
theorem symbol_pair_prim (F : Alphabet → Bool → ℕ) :
    Primrec (fun x : (Program × ℕ) × ℕ =>
      F (Post.work (input x.1.1 x.1.2) (Coding.cell x.2)) (decide (Coding.cell x.2 = 2))) := by
  have hm : Primrec (fun x : (Program × ℕ) × ℕ => decide (x.2 = 4)) :=
    Primrec.eq.decide.comp Primrec.snd (Primrec.const 4)
  have h := (Primrec.dom_finite (fun z : Alphabet × Bool => F z.1 z.2)).comp
    (work_prim.pair hm)
  refine h.of_eq ?_
  intro x
  have he : Coding.cell x.2 = 2 ↔ x.2 = 4 := by
    unfold Coding.cell
    split <;> omega
  simp only [decide_eq_decide.mpr he]

theorem symbol_prim (n : ℕ) (F : Alphabet → Bool → ℕ) :
    Primrec (fun x : Program × ℕ =>
      F (Post.work (input x.1 n) (Coding.cell x.2)) (decide (Coding.cell x.2 = 2))) :=
  (symbol_pair_prim F).comp
    (Primrec.pair (Primrec.pair Primrec.fst (Primrec.const n)) Primrec.snd)

end Billiards.Restart.Compiler
