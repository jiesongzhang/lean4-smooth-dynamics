module

public import Billiards.ComputedSweep
public import Billiards.OpticsVertex

/-!
# Effective names for the vertices of a mirror chain

At either side the data already contain the coordinates. At intermediate
sites the alternating center and the finitely iterated normal determine
the rational approximation. The index, chain depth and precision may all
vary with the discrete input.
-/

@[expose] public section

noncomputable section
namespace Billiards.Optics.Rational

open Billiards.Effective

variable {X : Type} [Primcodable X]

theorem site_val (r : ℚ) {d n j : X → ℕ} {a b : X → Vec}
    (hd : Primrec d) (hn : Primrec n) (hj : Primrec j) (ha : VVal a) (hb : VVal b) :
    VVal (fun x ↦ site (d x) r (n x) (a x) (b x) (j x)) := by
  have hleft : VVal (fun x ↦ ((a x).1,(b x).1)) := ⟨ha.1,hb.1⟩
  have hright : VVal (fun x ↦ ((a x).2,(b x).2)) := ⟨ha.2,hb.2⟩
  have rows : Rows (fun x ↦ finitePlan (startChord (a x) (b x))
      (endChord (a x) (b x)) (d x)) r :=
    finite_rows r (ha.start_val hb) (ha.end_val hb) hd
  have index : Primrec (fun x ↦ j x - 1) :=
    Primrec.nat_sub.comp hj (Primrec.const 1)
  have prec : Primrec (fun x ↦ n x + 6) :=
    Primrec.nat_add.comp hn (Primrec.const 6)
  have normal := rows.iterate_val prec index
  have center : VVal (fun x ↦ if (j x - 1) % 2 = 0 then ((0,1) : Vec) else (0,-1)) :=
    VVal.ite (Primrec.eq.comp (Primrec.nat_mod.comp index (Primrec.const 2)) (Primrec.const 0))
      (VVal.const (0,1)) (VVal.const (0,-1))
  have first : PrimrecPred (fun x ↦ j x = 0) := Primrec.eq.comp hj (Primrec.const 0)
  have last : PrimrecPred (fun x ↦ j x = d x + 2) :=
    Primrec.eq.comp hj (Primrec.nat_add.comp hd (Primrec.const 2))
  exact VVal.ite first hleft (VVal.ite last hright
    (center.add (VVal.scale (QVal.const r) normal)))

theorem site_program (r : ℚ) {d j : X → ℕ} (hd : Primrec d) (hj : Primrec j) :
    SweepNames (fun x n a b ↦ site (d x) r n a b (j x)) := by
  let Z := (X × GridPair × GridPair) × ℕ
  have hx : Primrec (fun z : Z ↦ z.1.1) := Primrec.fst.comp Primrec.fst
  have hu : Primrec (fun z : Z ↦ z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun z : Z ↦ z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (site_val r (hd.comp hx) Primrec.snd (hj.comp hx)
    (asVec_val hu) (asVec_val hv)).names

end Billiards.Optics.Rational
