module

public import Billiards.Roots
public import Billiards.OpticsRationalField

@[expose] public section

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
