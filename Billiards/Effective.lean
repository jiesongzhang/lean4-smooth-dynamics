module

public import Billiards.Dyadic

/-!
# Computability of the launch instruction

The output type is a pair of natural numbers encoding a dyadic real. No
computability instance is needed on the finite type of states or symbols.
Only the (numerical) symbol lookup and the support bound occur as input.
-/

@[expose] public section
namespace Billiards.Coding
open Billiards.Restart

def Binary.pack (x : Binary) : ℕ × ℕ := (x.num,x.exp)

namespace Effective

variable {X : Type} [Primcodable X]

theorem twoPow {f : X → ℕ} (hf : Computable f) :
    Computable (fun x ↦ 2 ^ f x : X → ℕ) := by
  have h : Computable₂ (fun _ : X ↦ fun s : ℕ × ℕ ↦ s.2 * 2) :=
    (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.const 2)).to₂
  apply (Computable.nat_rec hf (Computable.const 1) h).of_eq
  intro x
  induction f x with
  | zero => simp
  | succ n ih => simp [pow_succ,ih]

theorem add {x y : X → Binary}
    (hx : Computable (fun a ↦ (x a).pack))
    (hy : Computable (fun a ↦ (y a).pack)) :
    Computable (fun a ↦ ((x a).add (y a)).pack) := by
  have m := Primrec.nat_mul.to_comp
  have p := Primrec.nat_add.to_comp
  exact (p.comp (m.comp (Computable.fst.comp hx) (twoPow (Computable.snd.comp hy)))
    (m.comp (Computable.fst.comp hy) (twoPow (Computable.snd.comp hx)))).pair
      (p.comp (Computable.snd.comp hx) (Computable.snd.comp hy))

theorem mul {x y : X → Binary}
    (hx : Computable (fun a ↦ (x a).pack))
    (hy : Computable (fun a ↦ (y a).pack)) :
    Computable (fun a ↦ ((x a).mul (y a)).pack) :=
  (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hx) (Computable.fst.comp hy)).pair
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp hx) (Computable.snd.comp hy))

variable {A Q : Type} (D : Alphabet A) (a : ℕ)
  (t : X → ℤ → A)
  (h : Computable (fun z : X × ℕ ↦ (D.digit (t z.1 (cell z.2))).val))
include h

theorem prefixCode_computable {n : X → ℕ} (hn : Computable n) :
    Computable (fun x ↦ (prefixCode D (t x) a (n x)).pack) := by
  let step := fun (x : X) (u : ℕ × ℕ × ℕ) ↦
      ((Binary.mk u.2.1 u.2.2).add ⟨(D.digits (t x) u.1).val,a*(u.1+1)⟩).pack
  have hs : Computable₂ step := by
    let Y := X × ℕ × ℕ × ℕ
    have hd : Computable (fun z : Y ↦ (D.digits (t z.1) z.2.1).val) :=
      Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (h.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
    have he : Computable (fun z : Y ↦ a * (z.2.1 + 1)) :=
      Primrec.nat_mul.to_comp.comp (Computable.const a)
        (Computable.succ.comp (Computable.fst.comp Computable.snd))
    exact (add (x := fun z : Y ↦ ⟨z.2.2.1,z.2.2.2⟩)
      (y := fun z : Y ↦ ⟨(D.digits (t z.1) z.2.1).val,a*(z.2.1+1)⟩)
      (Computable.snd.comp Computable.snd) (hd.pair he)).to₂
  apply (Computable.nat_rec hn (Computable.const (Binary.ofNat 0).pack) hs).of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ i ih =>
    simp only [Nat.rec, ih,prefixCode]
    rfl

theorem input_computable (label : Q ↪ ℕ) (q : Q) (k : ℤ) (r : Binary)
    {L : X → ℕ} (hL : Computable L) :
    Computable (fun x ↦ (inputCode D label r a (L x) ⟨t x,q,k⟩).pack) := by
  have hn : Computable (fun x ↦ 2 * L x + 1) :=
    Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hL)
  have hpre := prefixCode_computable D a t h hn
  let v := Binary.mk 1 (2 * (idx k + 1))
  let w := Binary.ofNat (4 * (label q + 1))
  have hv : Computable (fun _ : X ↦ v.pack) := Computable.const _
  have hw : Computable (fun _ : X ↦ (w.mul r).pack) := Computable.const _
  have hr : Computable (fun _ : X ↦ r.pack) := Computable.const _
  exact add hw (mul hr (add hv (mul hv hpre)))

end Effective
end Billiards.Coding
