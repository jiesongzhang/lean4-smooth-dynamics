module

public import Billiards.EffectiveODE
public import Billiards.ExpNames
public import Billiards.OpticsRationalField
public import Billiards.Roots

@[expose] public section
section







/-!
# Primitive-recursive rational arithmetic for the optical recurrence

A rational is represented by two unsigned numerators and a denominator
offset by one. The codes need no normalization. In particular the field
operations below include the zero cases for inversion and division.
-/

namespace Billiards.Optics.Rational

abbrev RC := ℕ × ℕ × ℕ

def rat (d : RC) : ℚ := ((d.1:ℚ)-d.2.1)/(d.2.2+1)

def QVal {X : Type} [Primcodable X] (f : X → ℚ) : Prop :=
  ∃ p : X → RC, Primrec p ∧ ∀ x, rat (p x) = f x

namespace Fraction

def den (d : RC) : ℕ := d.2.2+1

theorem den_pos (d : RC) : 0 < den d := Nat.succ_pos _

theorem cast_pos (d : RC) : 0 < (den d:ℚ) := by exact_mod_cast den_pos d

theorem eval (d : RC) : rat d = ((d.1:ℚ)-d.2.1)/(den d:ℚ) := by
  simp only [rat,den,Nat.cast_add,Nat.cast_one]

def pack (a b c : ℕ) : RC := (a,b,c-1)

theorem pack_value (a b : ℕ) {c : ℕ} (hc : 0 < c) :
    rat (pack a b c) = ((a:ℚ)-b)/c := by
  have h : c-1+1 = c := Nat.sub_add_cancel hc
  rw [eval]
  change ((a:ℚ)-b)/((↑(c-1+1 : ℕ)):ℚ) = _
  rw [h]

def flip (d : RC) : RC := (d.2.1,d.1,d.2.2)

def plus (d e : RC) : RC :=
  pack (d.1*den e+e.1*den d) (d.2.1*den e+e.2.1*den d) (den d*den e)

def times (d e : RC) : RC :=
  pack (d.1*e.1+d.2.1*e.2.1) (d.1*e.2.1+d.2.1*e.1) (den d*den e)

def reciprocal (d : RC) : RC :=
  if d.2.1 < d.1 then pack (den d) 0 (d.1-d.2.1)
  else if d.1 < d.2.1 then pack 0 (den d) (d.2.1-d.1)
  else (0,0,0)

def truncate (d : RC) : RC := (d.1-d.2.1,0,d.2.2)

theorem flip_value (d : RC) : rat (flip d) = -rat d := by
  simp only [rat,flip]
  ring

theorem plus_value (d e : RC) : rat (plus d e) = rat d + rat e := by
  rw [plus,pack_value _ _ (Nat.mul_pos (den_pos d) (den_pos e)),eval d,eval e]
  push_cast
  have hd := cast_pos d
  have he := cast_pos e
  field_simp
  ring

theorem times_value (d e : RC) : rat (times d e) = rat d * rat e := by
  rw [times,pack_value _ _ (Nat.mul_pos (den_pos d) (den_pos e)),eval d,eval e]
  push_cast
  rw [div_mul_div_comm]
  ring

theorem reciprocal_value (d : RC) : rat (reciprocal d) = (rat d)⁻¹ := by
  rcases lt_trichotomy d.2.1 d.1 with h|h|h
  · rw [reciprocal,ite_eq_left h,pack_value _ _ (Nat.sub_pos_of_lt h),
      eval d,Nat.cast_zero,sub_zero,Nat.cast_sub h.le,inv_div]
  · rw [reciprocal,ite_eq_right (not_lt.mpr h.ge),ite_eq_right (not_lt.mpr h.le)]
    simp [rat,h]
  · rw [reciprocal,ite_eq_right (not_lt.mpr h.le),ite_eq_left h,
      pack_value _ _ (Nat.sub_pos_of_lt h),eval d,Nat.cast_zero,zero_sub,
      Nat.cast_sub h.le,inv_div]
    rw [show (d.2.1:ℚ)-d.1 = -((d.1:ℚ)-d.2.1) by ring,neg_div_neg_eq]

theorem truncate_value (d : RC) : rat (truncate d) = max (rat d) 0 := by
  have hp := cast_pos d
  rw [eval (truncate d),eval d]
  change ((↑(d.1-d.2.1 : ℕ):ℚ)-↑(0:ℕ))/(den d:ℚ) = _
  rw [Nat.cast_zero,sub_zero]
  rcases le_total d.2.1 d.1 with h|h
  · have hc : (d.2.1:ℚ) ≤ d.1 := by exact_mod_cast h
    rw [Nat.cast_sub h,max_eq_left (div_nonneg (sub_nonneg.mpr hc) hp.le)]
  · have hc : (d.1:ℚ) ≤ d.2.1 := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) hp.le)]

theorem floor_value (d : RC) : ⌊rat d⌋₊ = (d.1-d.2.1)/den d := by
  have hp := cast_pos d
  have he := Nat.mul_cast_floor_div_cancel (den_pos d).ne' (rat d)
  have hm : rat d * (den d:ℚ) = (d.1:ℚ)-d.2.1 := by
    rw [eval,div_mul_cancel₀ _ hp.ne']
  rw [← he,hm]
  rcases le_total d.2.1 d.1 with h|h
  · rw [← Nat.cast_sub h,Nat.floor_natCast]
  · have hc : (d.1:ℚ) ≤ d.2.1 := by exact_mod_cast h
    rw [Nat.floor_of_nonpos (sub_nonpos.mpr hc),Nat.sub_eq_zero_of_le h]

variable {X : Type} [Primcodable X] {p q : X → RC}

theorem den_prim (hp : Primrec p) : Primrec (fun x => den (p x)) :=
  Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp hp))

theorem pack_prim {a b c : X → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun x => pack (a x) (b x) (c x)) :=
  ha.pair (hb.pair (Primrec.nat_sub.comp hc (Primrec.const 1)))

theorem flip_prim (hp : Primrec p) : Primrec (fun x => flip (p x)) :=
  (Primrec.fst.comp (Primrec.snd.comp hp)).pair
    ((Primrec.fst.comp hp).pair (Primrec.snd.comp (Primrec.snd.comp hp)))

theorem plus_prim (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun x => plus (p x) (q x)) := by
  have a := Primrec.nat_add
  have m := Primrec.nat_mul
  have u := Primrec.fst.comp hp
  have v := Primrec.fst.comp (Primrec.snd.comp hp)
  have w := Primrec.fst.comp hq
  have z := Primrec.fst.comp (Primrec.snd.comp hq)
  have c := den_prim hp
  have d := den_prim hq
  exact pack_prim (a.comp (m.comp u d) (m.comp w c)) (a.comp (m.comp v d) (m.comp z c))
    (m.comp c d)

theorem times_prim (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun x => times (p x) (q x)) := by
  have a := Primrec.nat_add
  have m := Primrec.nat_mul
  have u := Primrec.fst.comp hp
  have v := Primrec.fst.comp (Primrec.snd.comp hp)
  have w := Primrec.fst.comp hq
  have z := Primrec.fst.comp (Primrec.snd.comp hq)
  exact pack_prim (a.comp (m.comp u w) (m.comp v z)) (a.comp (m.comp u z) (m.comp v w))
    (m.comp (den_prim hp) (den_prim hq))

theorem reciprocal_prim (hp : Primrec p) : Primrec (fun x => reciprocal (p x)) := by
  have u := Primrec.fst.comp hp
  have v := Primrec.fst.comp (Primrec.snd.comp hp)
  have c := den_prim hp
  exact Primrec.ite (Primrec.nat_lt.comp v u)
    (pack_prim c (Primrec.const 0) (Primrec.nat_sub.comp u v))
    (Primrec.ite (Primrec.nat_lt.comp u v)
      (pack_prim (Primrec.const 0) c (Primrec.nat_sub.comp v u))
      (Primrec.const (0,0,0)))

theorem diff_prim (hp : Primrec p) : Primrec (fun x => (p x).1-(p x).2.1) :=
  Primrec.nat_sub.comp (Primrec.fst.comp hp) (Primrec.fst.comp (Primrec.snd.comp hp))

theorem truncate_prim (hp : Primrec p) : Primrec (fun x => truncate (p x)) :=
  (diff_prim hp).pair ((Primrec.const 0).pair (Primrec.snd.comp (Primrec.snd.comp hp)))

theorem pow_prim : Primrec (fun n : ℕ => (2:ℕ)^n) := by
  have h : Primrec (Nat.rec (1:ℕ) (fun _ a => a*2)) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp₂ Primrec₂.right (Primrec₂.const 2))
  apply h.of_eq
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact congrArg (fun x : ℕ => x*2) ih

end Fraction

open Fraction

variable {X Y : Type} [Primcodable X] [Primcodable Y] {f g : X → ℚ} {k : X → ℕ}

namespace QVal

theorem const (q : ℚ) : QVal (fun _ : X => q) := by
  obtain ⟨a,b,h⟩ : ∃ a b : ℕ, (a:ℚ)-b = (q.num:ℚ) := by
    cases q.num with
    | ofNat n => exact ⟨n,0,by simp⟩
    | negSucc n => exact ⟨0,n+1,by simp⟩
  refine ⟨fun _ => pack a b q.den,Primrec.const _,?_⟩
  intro _
  rw [pack_value _ _ q.den_pos,h,q.num_div_den]

theorem nat (h : Primrec k) : QVal (fun x => (k x:ℚ)) := by
  refine ⟨fun x => (k x,0,0),h.pair (Primrec.const (0,0)),?_⟩
  intro x
  simp [rat]

theorem pull (hf : QVal f) {a : Y → X} (ha : Primrec a) :
    QVal (fun y => f (a y)) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨_,hp.comp ha,fun y => he (a y)⟩

theorem neg (hf : QVal f) : QVal (fun x => -f x) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨_,flip_prim hp,fun x => (flip_value (p x)).trans (congrArg Neg.neg (he x))⟩

theorem add (hf : QVal f) (hg : QVal g) : QVal (fun x => f x + g x) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hu⟩ := hg
  refine ⟨_,plus_prim hp hq,?_⟩
  intro x
  rw [plus_value,he,hu]

theorem sub (hf : QVal f) (hg : QVal g) : QVal (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : QVal f) (hg : QVal g) : QVal (fun x => f x * g x) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hu⟩ := hg
  refine ⟨_,times_prim hp hq,?_⟩
  intro x
  rw [times_value,he,hu]

theorem inv (hf : QVal f) : QVal (fun x => (f x)⁻¹) := by
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨_,reciprocal_prim hp,?_⟩
  intro x
  rw [reciprocal_value,he]

theorem div (hf : QVal f) (hg : QVal g) : QVal (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem positivePart (hf : QVal f) : QVal (fun x => max (f x) 0) := by
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨_,truncate_prim hp,?_⟩
  intro x
  rw [truncate_value,he]

theorem floor (hf : QVal f) : Primrec (fun x => ⌊f x⌋₊) := by
  obtain ⟨p,hp,he⟩ := hf
  apply (Primrec.nat_div.comp (diff_prim hp) (den_prim hp)).of_eq
  intro x
  rw [← he x,floor_value]

theorem twoPow (h : Primrec k) : QVal (fun x => (2:ℚ)^k x) := by
  have hh : Primrec (fun x => (2:ℕ)^k x) := pow_prim.comp h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using nat hh

end QVal
end Billiards.Optics.Rational
end
section




/-!
# Primitive arithmetic for one complete row of the rational normal sweep

The signed numerators and the common denominators are part of the
discrete computation. No oracle for the rational numbers is used.
-/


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
end
section




/-!
# Primitive-recursive selection of the rows in the optical plans

A signed row index is the difference of two natural numbers. Equality
with either endpoint and parity of the signed index are primitive
recursive on this representation, including for negative indices.
The two half-infinite plans have opposite choices of the even row.
-/



namespace Billiards.Optics.Rational

namespace PlanRows

variable {Y : Type} [Primcodable Y] {i k d m : Y → ℕ} {u v w : Y → Vec}

/-- The left endpoint is row zero. -/
theorem at_zero (hi : Primrec i) (hk : Primrec k) :
    PrimrecPred (fun y => (i y : ℤ) - k y = 0) := by
  have he : (fun y => (i y : ℤ) - k y = 0) = (fun y => i y = k y) := by
    funext y
    apply propext
    omega
  rw [he]
  exact Primrec.eq.comp hi hk

/-- Equality with the final row of the finite plan. -/
theorem at_end (hi : Primrec i) (hk : Primrec k) (hd : Primrec d) :
    PrimrecPred (fun y => (i y : ℤ) - k y = (d y : ℤ)) := by
  have he : (fun y => (i y : ℤ) - k y = (d y : ℤ)) =
      (fun y => i y = d y + k y) := by
    funext y
    apply propext
    omega
  rw [he]
  exact Primrec.eq.comp hi (Primrec.nat_add.comp hd hk)

theorem even_index (hi : Primrec i) (hk : Primrec k) :
    PrimrecPred (fun y => ((i y : ℤ) - k y) % 2 = 0) := by
  have he : (fun y => ((i y : ℤ) - k y) % 2 = 0) =
      (fun y => i y % 2 = k y % 2) := by
    funext y
    apply propext
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact Int.natCast_modEq_iff (a := i y) (b := k y) (n := 2)
  rw [he]
  exact Primrec.eq.comp (Primrec.nat_mod.comp hi (Primrec.const 2))
    (Primrec.nat_mod.comp hk (Primrec.const 2))

theorem step_choice (p : Prop) [Decidable p] (A B : Data) (n : ℕ) (r : ℚ) (x y z : Vec) :
    (if p then A else B).step n r x y z =
      if p then A.step n r x y z else B.step n r x y z := by
  by_cases h : p <;> simp [h]

theorem up_step (hm : Primrec m) (r : ℚ) (hu : VVal u) (hv : VVal v) (hw : VVal w) :
    VVal (fun y => up.step (m y) r (u y) (v y) (w y)) :=
  VVal.step hm r (VVal.const diameter) (VVal.const diameter) hu hv hw true true

theorem down_step (hm : Primrec m) (r : ℚ) (hu : VVal u) (hv : VVal v) (hw : VVal w) :
    VVal (fun y => down.step (m y) r (u y) (v y) (w y)) :=
  VVal.step hm r (VVal.const (-diameter)) (VVal.const (-diameter)) hu hv hw true true

theorem start_step (hm : Primrec m) (r : ℚ) {a : Y → Vec} (ha : VVal a)
    (hu : VVal u) (hv : VVal v) (hw : VVal w) :
    VVal (fun y => (start (a y)).step (m y) r (u y) (v y) (w y)) :=
  VVal.step hm r ha (VVal.const diameter) hu hv hw false true

theorem finish_step (hm : Primrec m) (r : ℚ) {b : Y → Vec} (hb : VVal b)
    (hu : VVal u) (hv : VVal v) (hw : VVal w) :
    VVal (fun y => (finish (b y)).step (m y) r (u y) (v y) (w y)) :=
  VVal.step hm r (VVal.const (-diameter)) hb hu hv hw true false

end PlanRows

open PlanRows

variable {X : Type} [Primcodable X]

theorem left_rows (r : ℚ) {a : X → Vec} (h : VVal a) :
    Rows (fun x => leftPlan (a x)) r := by
  intro Y _ j i k m hj hi hk hm u v w hu hv hw
  simp only [leftPlan, core, step_choice]
  exact VVal.ite (at_zero hi hk) (start_step hm r (h.pull hj) hu hv hw)
    (VVal.ite (even_index hi hk) (up_step hm r hu hv hw) (down_step hm r hu hv hw))

theorem right_rows (r : ℚ) {b : X → Vec} (h : VVal b) :
    Rows (fun x => rightPlan (b x)) r := by
  intro Y _ j i k m hj hi hk hm u v w hu hv hw
  simp only [rightPlan, step_choice]
  exact VVal.ite (at_zero hi hk) (finish_step hm r (h.pull hj) hu hv hw)
    (VVal.ite (even_index hi hk) (down_step hm r hu hv hw) (up_step hm r hu hv hw))

theorem finite_rows (r : ℚ) {a b : X → Vec} {d : X → ℕ}
    (ha : VVal a) (hb : VVal b) (hd : Primrec d) :
    Rows (fun x => finitePlan (a x) (b x) (d x)) r := by
  intro Y _ j i k m hj hi hk hm u v w hu hv hw
  simp only [finitePlan, core, step_choice]
  exact VVal.ite (at_zero hi hk) (start_step hm r (ha.pull hj) hu hv hw)
    (VVal.ite (at_end hi hk (hd.comp hj)) (finish_step hm r (hb.pull hj) hu hv hw)
      (VVal.ite (even_index hi hk) (up_step hm r hu hv hw) (down_step hm r hu hv hw)))

end Billiards.Optics.Rational
end
section




/-!
# Computing one site of the rational mirror iteration

At sweep t the list records the sites from j - (n-t) to j + (n-t).
Each update deletes the outer two sites. In the old list the new site's
center and two neighbors have indices k+1, k and k+2. The list at the
last sweep consists of the desired entry alone.
-/


noncomputable section

namespace Billiards.Optics.Rational

namespace Sweep

abbrev Stage (X : Type) := X × ℕ × List VC

def zeroCode : VC := ((0,0,0),(0,0,0))

theorem zero_value : vec zeroCode = (0 : Vec) := by
  apply Prod.ext <;> norm_num [vec,zeroCode,rat]

variable {X : Type}

def layers (n : X → ℕ) (p : Stage X × ℕ → VC) (x : X) : ℕ → List VC :=
  Nat.rec (motive := fun _ => List VC)
    ((List.range (2 * n x + 1)).map fun _ => zeroCode)
    (fun t l => (List.range (2 * (n x - (t+1)) + 1)).map fun k => p ((x,t,l),k))

def result (n : X → ℕ) (p : Stage X × ℕ → VC) (x : X) : VC :=
  (layers n p x (n x)).getI 0

theorem read_range (N k : ℕ) (f : ℕ → VC) (hk : k < N) :
    ((List.range N).map f).getI k = f k := by
  rw [List.getI_eq_getElem _ (by simpa using hk)]
  simp

def site (j n t k : ℕ) : ℤ := ((j+k : ℕ) : ℤ) - ((n-t : ℕ) : ℤ)

def Good (S : X → ℤ → Data) (r : ℚ) (n j : X → ℕ) (p : Stage X × ℕ → VC) : Prop :=
  ∀ (x : X) (t : ℕ) (l : List VC) (k : ℕ), vec (p ((x,t,l),k)) =
    (S x (site (j x) (n x) (t+1) k)).step (n x) r
      (vec (l.getI (k+1))) (vec (l.getI k)) (vec (l.getI (k+2)))

variable {S : X → ℤ → Data} {r : ℚ} {n j : X → ℕ} {p : Stage X × ℕ → VC}

theorem layers_succ (n : X → ℕ) (p : Stage X × ℕ → VC) (x : X) (t : ℕ) :
    layers n p x (t+1) =
      (List.range (2 * (n x - (t+1)) + 1)).map fun k => p ((x,t,layers n p x t),k) := rfl

theorem Good.layer (hp : Good S r n j p) (x : X) (t : ℕ) (ht : t ≤ n x)
    (k : ℕ) (hk : k < 2 * (n x - t) + 1) :
    vec ((layers n p x t).getI k) =
      iterate (S x) (n x) r t (site (j x) (n x) t k) := by
  revert k
  induction t with
  | zero =>
    intro k hk
    change vec (((List.range (2 * n x + 1)).map fun _ => zeroCode).getI k) = (0 : Vec)
    rw [read_range _ _ _ (by omega : k < 2 * n x + 1)]
    exact zero_value
  | succ t ih =>
    intro k hk
    have ht' : t ≤ n x := by omega
    let i := site (j x) (n x) (t+1) k
    have a : site (j x) (n x) t (k+1) = i := by unfold i site; omega
    have b : site (j x) (n x) t k = i-1 := by unfold i site; omega
    have c : site (j x) (n x) t (k+2) = i+1 := by unfold i site; omega
    rw [layers_succ, read_range _ _ _ hk]
    change vec (p ((x,t,layers n p x t),k)) = _
    rw [hp x t (layers n p x t) k, iterate,
      ih ht' (k+1) (by omega), ih ht' k (by omega), ih ht' (k+2) (by omega),
      a,b,c]

theorem Good.final_value (hp : Good S r n j p) (x : X) :
    vec (result n p x) = iterate (S x) (n x) r (n x) (j x) := by
  have e := hp.layer x (n x) le_rfl 0 (by omega)
  rw [show site (j x) (n x) (n x) 0 = (j x : ℤ) by unfold site; omega] at e
  exact e

variable [Primcodable X]

theorem layers_prim (hn : Primrec n) (hp : Primrec p) :
    Primrec (fun x => layers n p x (n x)) := by
  have init : Primrec (fun x => (List.range (2 * n x + 1)).map (fun _ => zeroCode)) :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.nat_mul.comp (Primrec.const 2) hn)))
      (show Primrec (fun _ : X × ℕ => zeroCode) from Primrec.const _).to₂
  have width : Primrec (fun z : Stage X => 2 * (n z.1 - (z.2.1 + 1)) + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_sub.comp (hn.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
  have update : Primrec₂ (fun x : X => fun z : ℕ × List VC =>
      (List.range (2 * (n x - (z.1+1)) + 1)).map fun k => p ((x,z),k)) :=
    (Primrec.list_map (Primrec.list_range.comp width) hp.to₂).to₂
  exact Primrec.nat_rec' hn init update

theorem result_prim (hn : Primrec n) (hp : Primrec p) :
    Primrec (result n p) :=
  Primrec.list_getI.comp (layers_prim hn hp) (Primrec.const 0)

theorem good_program (h : Rows S r) (hn : Primrec n) (hj : Primrec j) :
    ∃ p : Stage X × ℕ → VC, Primrec p ∧ Good S r n j p := by
  let Y := Stage X × ℕ
  have ha : Primrec (fun y : Y => y.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun y : Y => y.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec (fun y : Y => y.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun y : Y => j y.1.1 + y.2) :=
    Primrec.nat_add.comp (hj.comp ha) Primrec.snd
  have hk : Primrec (fun y : Y => n y.1.1 - (y.1.2.1 + 1)) :=
    Primrec.nat_sub.comp (hn.comp ha) (Primrec.succ.comp ht)
  have u : Primrec (fun y : Y => y.1.2.2.getI (y.2+1)) :=
    Primrec.list_getI.comp hl (Primrec.succ.comp Primrec.snd)
  have v : Primrec (fun y : Y => y.1.2.2.getI y.2) :=
    Primrec.list_getI.comp hl Primrec.snd
  have w : Primrec (fun y : Y => y.1.2.2.getI (y.2+2)) :=
    Primrec.list_getI.comp hl (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))
  obtain ⟨q,hq,eq⟩ := (h ha hi hk (hn.comp ha)
    (VVal.of_code u) (VVal.of_code v) (VVal.of_code w)).pack
  exact ⟨q,hq,fun x t l k => eq ((x,t,l),k)⟩

end Sweep

variable {X : Type} [Primcodable X] {S : X → ℤ → Data} {r : ℚ} {n j : X → ℕ}

/-- A finite primitive-recursive program computes the diagonal iteration
at any nonnegative site, with both precision and site supplied as inputs. -/
theorem Rows.iterate_val (h : Rows S r) (hn : Primrec n) (hj : Primrec j) :
    VVal (fun x => iterate (S x) (n x) r (n x) (j x)) := by
  obtain ⟨p,hp,hg⟩ := Sweep.good_program h hn hj
  have eq : (fun x => vec (Sweep.result n p x)) =
      fun x => iterate (S x) (n x) r (n x) (j x) := funext hg.final_value
  rw [← eq]
  exact VVal.of_code (Sweep.result_prim hn hp)

end Billiards.Optics.Rational
end
end
section







/-!
# Computability of the rational optical sweeps

All parameters of a sweep are allowed to vary, including the desired
precision and the number of intermediate reflections. The radius is a
fixed rational constant. The dyadic output programs are ordinary
Mathlib computable functions.
-/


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
  have hh := finite_rows r hl hr hj
  exact ⟨(hh.velocity_val hn (Primrec.const 0) hl).slope_val,
    (hh.velocity_val hn hj hr).neg.slope_val⟩

theorem limit_val (r : ℚ) (hn : Primrec n) (ha : VVal a) (hb : VVal b) :
    VVal (fun x ↦ limit r (n x) (a x) (b x)) := by
  have hl := ha.start_val hb
  have hr := ha.end_val hb
  exact ⟨((left_rows r hl).velocity_val hn (Primrec.const 0) hl).slope_val,
    ((right_rows r hr).velocity_val hn (Primrec.const 0) hr).neg.slope_val⟩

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
end
end
