module

public import Billiards.OpticsFraction

/-!
# Primitive arithmetic for one complete row of the rational normal sweep

The signed numerators and the common denominators are part of the
discrete computation. No oracle for the rational numbers is used.
-/

@[expose] public section
namespace Billiards.Optics.Rational

abbrev VC := RC × RC
def vec (d : VC) : Vec := (rat d.1,rat d.2)

variable {X Y : Type} [Primcodable X] [Primcodable Y]

def VVal (u : X → Vec) : Prop :=
  QVal (fun x ↦ (u x).1) ∧ QVal (fun x ↦ (u x).2)

variable {u v w a b : X → Vec} {n : X → ℕ}

def Rows (S : X → ℤ → Data) (r : ℚ) : Prop :=
  ∀ {Y : Type} [Primcodable Y] {a : Y → X} {i k m : Y → ℕ},
    Primrec a → Primrec i → Primrec k → Primrec m →
    ∀ {u v w : Y → Vec}, VVal u → VVal v → VVal w →
      VVal (fun y ↦ (S (a y) ((i y:ℤ)-k y)).step (m y) r (u y) (v y) (w y))

namespace VVal

theorem pack (h : VVal u) : ∃ p : X → VC, Primrec p ∧ ∀ x, vec (p x) = u x := by
  obtain ⟨⟨p,hp,he⟩,⟨q,hq,hf⟩⟩ := h
  exact ⟨fun x ↦ (p x,q x),hp.pair hq,fun x ↦ Prod.ext (he x) (hf x)⟩

theorem of_code {p : X → VC} (hp : Primrec p) : VVal (fun x ↦ vec (p x)) :=
  ⟨⟨_,Primrec.fst.comp hp,fun _ ↦ rfl⟩,⟨_,Primrec.snd.comp hp,fun _ ↦ rfl⟩⟩

theorem pull (h : VVal u) {j : Y → X} (hj : Primrec j) :
    VVal (fun y ↦ u (j y)) :=
  ⟨h.1.pull hj,h.2.pull hj⟩

theorem const (z : Vec) : VVal (fun _ : X ↦ z) :=
  ⟨QVal.const z.1,QVal.const z.2⟩

theorem ite {p : X → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (ha : VVal a) (hb : VVal b) : VVal (fun x ↦ if p x then a x else b x) := by
  obtain ⟨u,hu,he⟩ := ha.pack
  obtain ⟨v,hv,hf⟩ := hb.pack
  have ht : Primrec (fun x ↦ if p x then u x else v x) := Primrec.ite hp hu hv
  have hh : (fun x ↦ vec (if p x then u x else v x)) =
      fun x ↦ if p x then a x else b x := by
    funext x
    by_cases h : p x <;> simp [h,he,hf]
  rw [← hh]
  exact of_code ht

theorem neg (hu : VVal u) : VVal (fun x ↦ -u x) := ⟨hu.1.neg,hu.2.neg⟩

theorem add (hu : VVal u) (hv : VVal v) : VVal (fun x ↦ u x+v x) :=
  ⟨hu.1.add hv.1,hu.2.add hv.2⟩

theorem sub (hu : VVal u) (hv : VVal v) : VVal (fun x ↦ u x-v x) :=
  ⟨hu.1.sub hv.1,hu.2.sub hv.2⟩

theorem scale {c : X → ℚ} (hc : QVal c) (hu : VVal u) :
    VVal (fun x ↦ c x • u x) := ⟨hc.mul hu.1,hc.mul hu.2⟩

theorem square_val (hu : VVal u) : QVal (fun x ↦ square (u x)) := by
  simp only [square,pow_two]
  exact (hu.1.mul hu.1).add (hu.2.mul hu.2)

theorem index_val (hn : Primrec n) (hu : VVal u) :
    Primrec (fun x ↦ index (n x) (u x)) := by
  have h := QVal.twoPow hn
  have hk := ((h.mul h).mul hu.square_val).floor
  simp only [index,pow_two]
  exact Billiards.Effective.sqrt_prim.comp hk

theorem unit_val (hn : Primrec n) (hu : VVal u) :
    VVal (fun x ↦ unit (n x) (u x)) := by
  have hi := QVal.nat (index_val hn hu)
  exact scale (((hi.add (QVal.const 1)).div (QVal.twoPow hn)).inv) hu

theorem leg_val (hn : Primrec n) (r : ℚ) (ha : VVal a) (hu : VVal u) (hv : VVal v) :
    VVal (fun x ↦ leg (n x) r (a x) (u x) (v x)) :=
  unit_val hn (ha.add (scale (QVal.const r) (hu.sub hv)))

theorem step (hn : Primrec n) (r : ℚ) (ha : VVal a) (hb : VVal b)
    (hu : VVal u) (hv : VVal v) (hw : VVal w) (l t : Bool) :
    VVal (fun x ↦ (Data.mk (a x) (b x) l t).step (n x) r (u x) (v x) (w x)) := by
  have hl : VVal (fun x ↦ if l then v x else 0) := by
    cases l
    · exact const 0
    · exact hv
  have ht : VVal (fun x ↦ if t then w x else 0) := by
    cases t
    · exact const 0
    · exact hw
  exact unit_val hn ((leg_val hn r ha hu hl).add (leg_val hn r hb hu ht))

theorem slope_val (hu : VVal u) : QVal (fun x ↦ slope (u x)) :=
  hu.2.neg.div ((QVal.const 1).add hu.1.positivePart)

theorem start_val (hu : VVal u) (hv : VVal v) : VVal (fun x ↦ startChord (u x) (v x)) :=
  ⟨hu.1.neg,(QVal.const 1).sub hv.1⟩

theorem end_val (hu : VVal u) (hv : VVal v) : VVal (fun x ↦ endChord (u x) (v x)) :=
  ⟨hu.2.neg,(QVal.const (-1)).sub hv.2⟩

end VVal
end Billiards.Optics.Rational
