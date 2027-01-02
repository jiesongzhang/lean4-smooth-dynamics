module

public import Billiards.EffectiveODE
public import Billiards.EntropyPlans
public import Billiards.RestartSweep
public import Billiards.ExpNames

/-!
# Computability of the rational optical sweeps

All parameters of a sweep are allowed to vary, including the desired
precision and the number of intermediate reflections. The radius is a
fixed rational constant. The dyadic output programs are ordinary
Mathlib computable functions.
-/

@[expose] public section
noncomputable section
namespace Billiards.Optics.Rational
open Billiards.Effective Set

variable {X : Type} [Primcodable X] {S : X → ℤ → Data} {r : ℚ}
    {n j : X → ℕ} {a b : X → Vec}

theorem Rows.velocity_val (h : Rows S r) (hn : Primrec n) (hj : Primrec j)
    (ha : VVal a) : VVal (fun x ↦ velocity (S x) r (n x) (a x) (j x)) := by
  have hm : Primrec (fun x ↦ n x + 3) :=
    Primrec.nat_add.comp hn (Primrec.const 3)
  have hk : Primrec (fun x ↦ n x + 3 + 6) :=
    Primrec.nat_add.comp hm (Primrec.const 6)
  exact VVal.leg_val hm r ha (h.iterate_val hk hj) (VVal.const 0)

theorem finite_val (r : ℚ) (hj : Primrec j) (hn : Primrec n) (ha : VVal a) (hb : VVal b) :
    VVal (fun x ↦ finite (j x) r (n x) (a x) (b x)) := by
  have hl := ha.start_val hb
  have hr := ha.end_val hb
  have hh : Rows (fun x ↦ finitePlan (startChord (a x) (b x)) (endChord (a x) (b x)) (j x)) r :=
    finite_rows r hl hr hj
  exact ⟨(hh.velocity_val hn (Primrec.const 0) hl).slope_val,
    (hh.velocity_val hn hj hr).neg.slope_val⟩

theorem limit_val (r : ℚ) (hn : Primrec n) (ha : VVal a) (hb : VVal b) :
    VVal (fun x ↦ limit r (n x) (a x) (b x)) := by
  have hl := ha.start_val hb
  have hr := ha.end_val hb
  have hL : Rows (fun x ↦ leftPlan (startChord (a x) (b x))) r := left_rows r hl
  have hR : Rows (fun x ↦ rightPlan (endChord (a x) (b x))) r := right_rows r hr
  exact ⟨(hL.velocity_val hn (Primrec.const 0) hl).slope_val,
    (hR.velocity_val hn (Primrec.const 0) hr).neg.slope_val⟩

theorem QVal.names {f : X → ℚ} (h : QVal f) :
    Names (fun x ↦ (f x : ℝ)) := by
  obtain ⟨p,hp,he⟩ := h
  have h₁ := nat_names (Primrec.fst.comp hp).to_comp
  have h₂ := nat_names (Primrec.fst.comp (Primrec.snd.comp hp)).to_comp
  have h₃ := (nat_names (Primrec.snd.comp (Primrec.snd.comp hp)).to_comp).add Names.one
  have hv := (h₁.sub h₂).quotient h₃ (fun _ ↦ by positivity)
  have eq (x : X) : (f x : ℝ) =
      (((p x).1:ℝ)-((p x).2.1:ℝ))/(((p x).2.2:ℝ)+1) := by
    rw [← he x,rat]
    simp
  simp only [eq]
  exact hv

theorem VVal.names (h : VVal a) : PairNames (fun x ↦ pair (a x)) :=
  ⟨h.1.names,h.2.names⟩

theorem asRat_val {q : X → Number} (hq : Primrec q) :
    QVal (fun x ↦ asRat (q x)) := by
  have h₁ := QVal.nat (Primrec.fst.comp hq)
  have h₂ := QVal.nat (Primrec.fst.comp (Primrec.snd.comp hq))
  have h₃ := QVal.twoPow (Primrec.snd.comp (Primrec.snd.comp hq))
  exact (h₁.sub h₂).mul h₃.inv

theorem asVec_val {q : X → GridPair} (hq : Primrec q) :
    VVal (fun x ↦ asVec (q x)) :=
  ⟨asRat_val (Primrec.fst.comp hq),asRat_val (Primrec.snd.comp hq)⟩

theorem finite_program (r : ℚ) (hj : Primrec j) :
    SweepNames (fun x ↦ finite (j x) r) := by
  let Z := (X × GridPair × GridPair) × ℕ
  have hu : Primrec (fun z : Z ↦ z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun z : Z ↦ z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (finite_val r (hj.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    (asVec_val hu) (asVec_val hv)).names

theorem limit_program (r : ℚ) :
    SweepNames (fun _ : X ↦ limit r) := by
  let Z := (X × GridPair × GridPair) × ℕ
  have hu : Primrec (fun z : Z ↦ z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun z : Z ↦ z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (limit_val r Primrec.snd (asVec_val hu) (asVec_val hv)).names

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : Frame E) (hr : |(r:ℝ)| ≤ (1:ℝ)/1024)
    {v : X → Window} {t : X → ℝ} {α : X → ℝ → Pair}

theorem computable_pair (hj : Primrec j) (hv : Window.Numerical v)
    (ht : Names t) (hb : ∀ x, t x ∈ Ioo (-2:ℝ) 2)
    (h : ∀ x, (v x).Solution (f.finiteField hr (j x)) (α x)) :
    PairNames (fun x ↦ α x (t x)) :=
  paired_solution f hr (finite_program r hj) hv ht hb h

theorem computable_reference (hv : Window.Numerical v) (ht : Names t)
    (hb : ∀ x, t x ∈ Ioo (-2:ℝ) 2)
    (h : ∀ x, (v x).Solution (f.refField hr) (α x)) :
    PairNames (fun x ↦ α x (t x)) :=
  reference_solution f hr (limit_program r) hv ht hb h

end Billiards.Optics.Rational
