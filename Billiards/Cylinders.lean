module

public import Billiards.Encoding

/-!
# Prefixes are mapped by affine bijections

Each source cylinder has a well-defined target cylinder. The source and target
use the *old* word length, even when the head moves. The normalized parameter
in the source reappears unchanged in the target.
-/

@[expose] public section
noncomputable section
namespace Billiards.Coding

open Billiards.Restart
variable {A Q : Type} (D : Alphabet A) (label : Q ↪ ℕ) (ρ : ℝ) (hρ : 0 < ρ)

def Alphabet.cylinder (t : ℤ → A) (n : ℕ) : Beam :=
  ⟨D.left t n, D.size n, D.size_pos n⟩

theorem Alphabet.cylinder_inside (t : ℤ → A) (n : ℕ) : (D.cylinder t n).Inside := by
  have h := D.right_le t (Nat.zero_le n)
  have k := D.left_le t (Nat.zero_le n)
  change 0 ≤ D.left t n ∧ D.left t n + D.size n ≤ 1
  simpa [left, size] using And.intro k h

theorem Alphabet.cylinder_separated {t u : ℤ → A} {m n : ℕ}
    (h : ∃ i, i < min m n ∧ t (cell i) ≠ u (cell i)) :
    (D.cylinder t m).Separated (D.cylinder u n) := by
  rcases D.gap h with h|h
  · exact Beam.separated_of_gap _ _ h
  · exact Or.symm (Beam.separated_of_gap (D.cylinder u n) (D.cylinder t m) h)

def beam (c : Config Q A) (n : ℕ) : Beam :=
  (box label ρ hρ c.state c.head).sub (D.cylinder c.tape n)

theorem height_beam (c : Config Q A) (n : ℕ) :
    height D label ρ c = (beam D label ρ hρ c n).point (D.tail c.tape n) := by
  rw [height_box D label ρ hρ, D.split_tape c.tape n, beam, Beam.sub_point]
  rfl

theorem beam_mem (c : Config Q A) (n : ℕ) :
    height D label ρ c ∈ (beam D label ρ hρ c n).body := by
  rw [height_beam D label ρ hρ c n]
  exact Beam.point_mem _ (D.tail_mem _ _)

/-- An equivalence relation spelling out which part of a configuration a branch reads. -/
structure Agree (c d : Config Q A) (n : ℕ) : Prop where
  state : c.state = d.state
  head : c.head = d.head
  word : ∀ i < n, c.tape (cell i) = d.tape (cell i)

theorem Agree.beam_eq {c d : Config Q A} {n : ℕ} (h : Agree c d n) :
    beam D label ρ hρ c n = beam D label ρ hρ d n := by
  simp only [beam, Alphabet.cylinder, h.state, h.head, D.left_eq h.word]

theorem beam_separated {c d : Config Q A} {n : ℕ} (h : ¬ Agree c d n) :
    (beam D label ρ hρ c n).Separated (beam D label ρ hρ d n) := by
  by_cases hs : c.state = d.state
  · by_cases hk : c.head = d.head
    · have hd : ∃ i, i < min n n ∧ c.tape (cell i) ≠ d.tape (cell i) := by
        by_contra! hall
        exact h ⟨hs,hk,fun i hi ↦ hall i (by simpa)⟩
      unfold beam
      rw [hs, hk]
      exact Beam.sub_separated _ (D.cylinder_separated hd)
    · exact (box_sep label ρ hρ (p := c.state) (q := d.state)
        (Or.inr hk)).restrict (D.cylinder_inside _ _) (D.cylinder_inside _ _)
  · exact (box_sep label ρ hρ (k := c.head) (l := d.head)
      (Or.inl hs)).restrict (D.cylinder_inside _ _) (D.cylinder_inside _ _)

theorem Agree.read {c d : Config Q A} {n : ℕ} (h : Agree c d n) (hi : idx c.head < n) :
    c.tape c.head = d.tape d.head := by
  have he := h.word _ hi
  rw [cell_idx, h.head] at he
  rwa [h.head]

theorem Agree.forward {c d : Config Q A} {n : ℕ} (h : Agree c d n)
    (T : Table Q A) (hi : idx c.head < n) : Agree (T.step c) (T.step d) n := by
  have hp : T.pair (c.state,c.tape c.head) = T.pair (d.state,d.tape d.head) := by
    rw [h.read hi,h.state]
  constructor
  · simp only [Table.step,hp]
  · simp only [Table.step,hp]
    rw [h.head]
  · intro i hlt
    simp only [Table.step,hp]
    simp only [h.head,write,h.word i hlt]

theorem Agree.backward {c d : Config Q A} {n : ℕ} (T : Table Q A)
    (h : Agree (T.step c) (T.step d) n) (hi : idx c.head < n) :
    Agree c d n := by
  have hs := h.state
  have hk := h.head
  let a := T.pair (c.state,c.tape c.head)
  let b := T.pair (d.state,d.tape d.head)
  change a.1 = b.1 at hs
  change c.head + T.move a.1 = d.head + T.move b.1 at hk
  rw [hs] at hk
  have he := add_right_cancel hk
  have hw := h.word _ hi
  rw [cell_idx] at hw
  change write c.tape c.head a.2 c.head = write d.tape d.head b.2 c.head at hw
  rw [write_here, he, write_here] at hw
  have hp : (c.state,c.tape c.head) = (d.state,d.tape d.head) :=
    T.pair.injective (Prod.ext hs hw)
  refine ⟨congrArg Prod.fst hp,he,?_⟩
  intro i hlt
  by_cases hcell : cell i = c.head
  · rw [hcell,show c.tape c.head = d.tape d.head from congrArg Prod.snd hp,he]
  · have hh : cell i ≠ d.head := by rwa [← he]
    exact (T.unchanged c _ hcell).symm.trans ((h.word i hlt).trans (T.unchanged d _ hh))

end Billiards.Coding
