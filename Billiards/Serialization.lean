module

public import Billiards.Effective
public import Billiards.Realization

/-!
# Exact evaluation on all finite configurations

The discrete input has four fields. They are the numerical state,
the zigzag index of the head, a support radius and the list of symbol
numbers in zigzag order. All four fields can vary at once. In particular
the program below does not contain the transition table.
-/

@[expose] public section
namespace Billiards.Coding
open Restart

abbrev Record := ℕ × ℕ × ℕ × List ℕ

def readPrefix (b : ℕ) (l : List ℕ) : ℕ → Binary
  | 0 => .ofNat 0
  | n+1 => (readPrefix b l n).add ⟨2*l.getI n, b*(n+1)⟩

def readHeight (a b : ℕ) (x : Record) : Binary :=
  let r := Binary.mk 1 a
  let q := Binary.ofNat (4 * (x.1+1))
  let k := Binary.mk 1 (2 * (x.2.1+1))
  let t := readPrefix b x.2.2.2 (2*x.2.2.1+1)
  (q.mul r).add (r.mul (k.add (k.mul t)))

theorem readPrefix_comp (b : ℕ) {X : Type} [Primcodable X] {l : X → List ℕ} {n : X → ℕ}
    (hl : Computable l) (hn : Computable n) :
    Computable (fun z ↦ (readPrefix b (l z) (n z)).pack) := by
  let update (z : X) (s : ℕ × ℕ × ℕ) :=
    ((Binary.mk s.2.1 s.2.2).add ⟨2*(l z).getI s.1,b*(s.1+1)⟩).pack
  have hu : Computable₂ update := by
    let Y := X × ℕ × ℕ × ℕ
    have hi : Computable (fun z : Y ↦ z.2.1) := Computable.fst.comp Computable.snd
    have hd := Primrec.list_getI.to_comp.comp (hl.comp Computable.fst) hi
    have hm := Primrec.nat_mul.to_comp
    exact (Effective.add (x := fun z : Y ↦ ⟨z.2.2.1,z.2.2.2⟩)
      (y := fun z : Y ↦ ⟨2*(l z.1).getI z.2.1,b*(z.2.1+1)⟩)
      (Computable.snd.comp Computable.snd)
      ((hm.comp (Computable.const 2) hd).pair
        (hm.comp (Computable.const b) (Computable.succ.comp hi)))).to₂
  apply (Computable.nat_rec hn (Computable.const (Binary.ofNat 0).pack) hu).of_eq
  intro z
  induction n z with
  | zero => rfl
  | succ i ih =>
    simp only [ih,readPrefix]
    rfl

theorem readHeight_comp (a b : ℕ) :
    Computable (fun z ↦ (readHeight a b z).pack) := by
  let r := Binary.mk 1 a
  let q (x : Record) := Binary.ofNat (4*(x.1+1))
  let k (x : Record) := Binary.mk 1 (2*(x.2.1+1))
  have hm := Primrec.nat_mul.to_comp
  have hr : Computable (fun _ : Record ↦ r.pack) := Computable.const _
  have hq : Computable (fun z ↦ (q z).pack) :=
    (hm.comp (Computable.const 4) (Computable.succ.comp Computable.fst)).pair
      (Computable.const 0)
  have hk : Computable (fun z ↦ (k z).pack) :=
    (Computable.const 1).pair (hm.comp (Computable.const 2)
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  have hl : Computable (fun z : Record ↦ z.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hn : Computable (fun z : Record ↦ 2*z.2.2.1+1) :=
    Computable.succ.comp (hm.comp (Computable.const 2)
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  have ht := readPrefix_comp b hl hn
  exact Effective.add (Effective.mul hq hr) (Effective.mul hr (Effective.add hk (Effective.mul hk ht)))

variable {A Q : Type} {blank : A} {δ : ℝ} (P : Parameters A Q blank δ)

/-- Serialization only requires a finite number of symbol queries. -/
def recordOf (c : Config Q A) (L : ℕ) : Record :=
  (P.label c.state,idx c.head,L,
    (List.range (2*L+1)).map fun i ↦ (P.alphabet.digit (c.tape (cell i))).val)

theorem readHeight_eq (c : Config Q A) (L : ℕ) :
    readHeight P.a P.b (recordOf P c L) =
      inputCode P.alphabet P.label ⟨1,P.a⟩ P.b L c := by
  have h (n : ℕ) (hn : n ≤ 2*L+1) :
      readPrefix P.b (recordOf P c L).2.2.2 n = prefixCode P.alphabet c.tape P.b n := by
    induction n with
    | zero => rfl
    | succ i ih =>
      have he : (recordOf P c L).2.2.2.getI i =
          (P.alphabet.digit (c.tape (cell i))).val := by
        have hi : i < 2*L+1 := hn
        simp [recordOf,List.getI_eq_getElem?_getD,hi]
      rw [readPrefix,prefixCode,ih (by omega),he]
      rfl
  unfold readHeight
  change ((Binary.ofNat _).mul _).add ((Binary.mk 1 P.a).mul
    ((Binary.mk 1 _).add ((Binary.mk 1 _).mul
      (readPrefix P.b (recordOf P c L).2.2.2 (2*L+1))))) = _
  rw [h _ le_rfl]
  rfl

theorem exact_encoder :
    ∃ e : Record → ℕ × ℕ, Computable e ∧ ∀ c : Config Q A, ∀ L : ℕ,
      (∀ k : ℤ, L < k.natAbs → c.tape k = blank) →
      (Binary.mk (e (recordOf P c L)).1 (e (recordOf P c L)).2).val =
        height P.alphabet P.label P.scale c := by
  refine ⟨_,readHeight_comp P.a P.b,?_⟩
  intro c L hl
  change (readHeight P.a P.b (recordOf P c L)).val = _
  rw [readHeight_eq,inputCode_correct _ _ _ P.radix blank P.zero _ _ hl]
  simp [Binary.val,Parameters.scale]

end Billiards.Coding
