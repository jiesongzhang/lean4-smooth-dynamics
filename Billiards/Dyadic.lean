module

public import Billiards.Encoding

/-!
# Exact finite inputs

Use a pair of naturals (numerator, exponent) to represent a nonnegative
dyadic rational. The finite encoder below is executable on a tape function,
a support bound and finite lookups. It never reads the transition rules.
-/

@[expose] public section
namespace Billiards.Coding
open Billiards.Restart

structure Binary where
  num : ℕ
  exp : ℕ
  deriving Repr, DecidableEq

namespace Binary

def ofNat (v : ℕ) : Binary := ⟨v,0⟩

def add (x y : Binary) : Binary :=
  ⟨x.num * 2^y.exp + y.num * 2^x.exp, x.exp + y.exp⟩

def mul (x y : Binary) : Binary := ⟨x.num * y.num, x.exp + y.exp⟩

noncomputable def val (x : Binary) : ℝ := x.num * ((2:ℝ)^x.exp)⁻¹

theorem nonneg (x : Binary) : 0 ≤ x.val := by
  unfold val
  positivity

@[simp] theorem val_nat (v : ℕ) : (ofNat v).val = v := by
  simp [ofNat,val]

@[simp] theorem val_add (x y : Binary) : (x.add y).val = x.val + y.val := by
  simp only [val,add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp

@[simp] theorem val_mul (x y : Binary) : (x.mul y).val = x.val * y.val := by
  simp only [val,mul,Nat.cast_mul,pow_add,mul_inv]
  ring

end Binary

variable {A Q : Type} (D : Alphabet A) (label : Q ↪ ℕ)

def prefixCode (t : ℤ → A) (a : ℕ) : ℕ → Binary
  | 0 => .ofNat 0
  | n+1 => (prefixCode t a n).add ⟨(D.digits t n).val, a * (n+1)⟩

theorem prefixCode_correct (t : ℤ → A) {a : ℕ} (ha : D.base = 2^a) (n : ℕ) :
    (prefixCode D t a n).val = D.left t n := by
  induction n with
  | zero => simp [prefixCode, Alphabet.left]
  | succ n ih =>
    rw [prefixCode, Binary.val_add, ih]
    unfold Alphabet.left
    rw [Finset.sum_range_succ]
    congr 1
    simp only [Binary.val,Real.ofDigitsTerm,pow_mul]
    have hc : (D.base : ℝ) = (2:ℝ)^a := by exact_mod_cast ha
    rw [hc]

def inputCode (r : Binary) (a L : ℕ) (c : Config Q A) : Binary :=
  let q := Binary.ofNat (4 * (label c.state + 1))
  let k := Binary.mk 1 (2 * (idx c.head + 1))
  let t := prefixCode D c.tape a (2*L+1)
  (q.mul r).add (r.mul (k.add (k.mul t)))

theorem tape_finite (blank : A) (hblank : (D.digit blank).val = 0)
    (t : ℤ → A) (L : ℕ) (hs : ∀ k : ℤ, L < k.natAbs → t k = blank) :
    D.tape t = D.left t (2*L+1) := by
  have hz : D.tail t (2*L+1) = 0 := by
    unfold Alphabet.tail Real.ofDigits
    calc
      _ = ∑' _i : ℕ, (0 : ℝ) := ?_
      _ = 0 := tsum_zero
    refine tsum_congr fun i ↦ ?_
    have hi := idx_le (cell (i + (2*L+1)))
    rw [idx_cell] at hi
    have he := hs (cell (i + (2*L+1))) (by omega)
    simp [Real.ofDigitsTerm,Alphabet.digits,Alphabet.double,he,hblank]
  rw [D.split_tape t (2*L+1),hz,mul_zero,add_zero]

theorem inputCode_correct (r : Binary) {a : ℕ} (ha : D.base = 2^a)
    (blank : A) (hblank : (D.digit blank).val = 0)
    (L : ℕ) (c : Config Q A) (hs : ∀ k : ℤ, L < k.natAbs → c.tape k = blank) :
    (inputCode D label r a L c).val = height D label r.val c := by
  have hslt : (Binary.mk 1 (2 * (idx c.head+1))).val =
      (1/4:ℝ) ^ (idx c.head + 1) := by
    simp only [Binary.val,pow_mul]
    norm_num
    rw [one_div,inv_pow]
  simp only [inputCode, Binary.val_add, Binary.val_mul, Binary.val_nat, hslt,
    prefixCode_correct D _ ha, height, Beam.point, slot, tape_finite D blank hblank _ L hs]
  push_cast
  ring

end Billiards.Coding
