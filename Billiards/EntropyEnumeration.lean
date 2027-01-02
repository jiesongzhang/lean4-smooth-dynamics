module

public import Billiards.EntropyScale
public import Billiards.Parameters
public import Billiards.Dyadic

/-!
# Finite search and exact dyadic endpoints

Compute the level of an address by integer arithmetic, using the final
symbol of its finite word. Enumerate the complete list below a level and
supply both endpoints of each beam as numerator-exponent pairs.
-/

@[expose] public section
namespace Billiards.Entropy

open Billiards.Coding Billiards.Restart

variable {A Q : Type} {blank : A} {δ : ℝ}

/-- The finite instruction determines the new head position. -/
def nextHead (T : Table Q A) (i : Address Q A) : ℤ :=
  i.1 + T.move (T.pair (i.2.1, i.2.2 (Fin.last (idx i.1)))).1

theorem nextHead_eq (blank : A) (T : Table Q A) (i : Address Q A) :
    nextHead T i = (T.step (reprAt blank i)).head := by
  simp [nextHead, Table.step, reprAt, Fin.last]

def indexLevel (a b : ℕ) (T : Table Q A) (i : Address Q A) :=
  scale a b i.1 (nextHead T i)

variable (P : Parameters A Q blank δ) (T : Table Q A)

theorem indexLevel_eq (i : Address Q A) :
    indexLevel P.a P.b T i =
      beamScale (source P.alphabet P.label P.scale P.pos blank i)
        (target P.alphabet P.label P.scale P.pos blank T i) := by
  have he := matched_scale P.alphabet P.label P.pos blank T rfl P.radix (reprAt blank i)
  rw [address_reprAt] at he
  rw [indexLevel, nextHead_eq blank]
  exact he.symm

section Enumeration

variable [Fintype Q] [Fintype A] [DecidableEq Q] [DecidableEq A]

/-- Executable finite search. No comparison of real numbers is involved. -/
def addressesBelow (a b : ℕ) (T : Table Q A) (n : ℕ) : Finset (Address Q A) :=
  let pool := (Finset.univ : Finset (addressRange Q A n)).image (forgetBound n)
  pool.filter fun i => indexLevel a b T i ≤ n

theorem addressesBelow_correct (i : Address Q A) (n : ℕ) :
    i ∈ addressesBelow P.a P.b T n ↔
      beamScale (source P.alphabet P.label P.scale P.pos blank i)
        (target P.alphabet P.label P.scale P.pos blank T i) ≤ n := by
  rw [addressesBelow, Finset.mem_filter, indexLevel_eq P T]
  refine ⟨fun h => h.2, fun hi => ⟨?_, hi⟩⟩
  obtain ⟨j, hj⟩ := scale_range P.alphabet P.label P.pos blank T rfl P.radix n hi
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩

end Enumeration

/-- Numerator and exponent for the left endpoint and for the width. -/
def dyadicBeam (c : Config Q A) (n : ℕ) : Binary × Binary :=
  let r := Binary.mk 1 P.a
  let k := Binary.mk 1 (2 * (idx c.head + 1))
  let q := Binary.ofNat (4 * (P.label c.state + 1))
  let t := prefixCode P.alphabet c.tape P.b n
  ((q.mul r).add (r.mul (k.add (k.mul t))),
    Binary.mk 1 (P.a + P.b * n + 2 * (idx c.head + 1)))

theorem dyadicBeam_eq (c : Config Q A) (n : ℕ) :
    (dyadicBeam P c n).1.val = (beam P.alphabet P.label P.scale P.pos c n).left ∧
    (dyadicBeam P c n).2.val = (beam P.alphabet P.label P.scale P.pos c n).width := by
  have hr : (Binary.mk 1 P.a).val = P.scale := by simp [Binary.val, Parameters.scale]
  have hk : (Binary.mk 1 (2 * (idx c.head+1))).val =
      (1/4:ℝ) ^ (idx c.head + 1) := by
    simp only [Binary.val, pow_mul]
    norm_num
    rw [one_div, inv_pow]
  constructor
  · simp only [dyadicBeam, Binary.val_add, Binary.val_mul, Binary.val_nat, hr, hk,
      prefixCode_correct P.alphabet _ P.radix, beam, box, Beam.sub, Beam.point, slot,
      stateSlot, Alphabet.cylinder]
    push_cast
    ring
  · rw [beam_width P.alphabet P.label P.pos rfl P.radix]
    simp only [dyadicBeam, Binary.val, Nat.cast_one, one_mul]

def endpoints (c : Config Q A) (n : ℕ) : Binary × Binary :=
  let d := dyadicBeam P c n
  (d.1, d.1.add d.2)

theorem endpoints_eq (c : Config Q A) (n : ℕ) :
    (beam P.alphabet P.label P.scale P.pos c n).body =
      Set.Icc (endpoints P c n).1.val (endpoints P c n).2.val := by
  simp only [endpoints, Binary.val_add, (dyadicBeam_eq P c n).1, (dyadicBeam_eq P c n).2, Beam.body]

theorem paired_endpoints (i : Address Q A) :
    let n := idx i.1 + 1
    let src := endpoints P (reprAt blank i) n
    let dst := endpoints P (T.step (reprAt blank i)) n
    (source P.alphabet P.label P.scale P.pos blank i).body = Set.Icc src.1.val src.2.val ∧
    (target P.alphabet P.label P.scale P.pos blank T i).body = Set.Icc dst.1.val dst.2.val :=
  ⟨endpoints_eq P _ _, endpoints_eq P _ _⟩

end Billiards.Entropy
