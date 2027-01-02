module

public import Billiards.Cylinders

/-!
# The countable family of matched beams (§2.2)

Every index consists of a head position, a state, and a finite prefix.
We prove separation on each side separately. An incoming displacement
determines the old head from the output label, which is essential on the
target side. A common output prefix would recover a common input prefix.
-/

@[expose] public section
noncomputable section
namespace Billiards.Coding
open Billiards.Restart

abbrev Address (Q A : Type) := Σ k : ℤ, Q × (Fin (idx k + 1) → A)

variable {Q A : Type}

theorem countable_addresses [Finite Q] [Finite A] : Countable (Address Q A) := by
  unfold Address
  infer_instance

def address (c : Config Q A) : Address Q A :=
  ⟨c.head,c.state,fun i ↦ c.tape (cell i.val)⟩

def reprAt (blank : A) (a : Address Q A) : Config Q A :=
  ⟨fun k ↦ if h : idx k < idx a.1 + 1 then a.2.2 ⟨idx k,h⟩ else blank,
    a.2.1,a.1⟩

@[simp] theorem address_reprAt (blank : A) (a : Address Q A) :
    address (reprAt blank a) = a := by
  rcases a with ⟨k,q,w⟩
  have h : (fun i : Fin (idx k+1) ↦ (reprAt blank ⟨k,q,w⟩).tape (cell i.val)) = w := by
    funext i
    simp [reprAt,idx_cell,i.isLt]
  exact congrArg (fun f ↦ (⟨k,q,f⟩ : Address Q A)) h

theorem agree_reprAt (blank : A) (c : Config Q A) :
    Agree c (reprAt blank (address c)) (idx c.head+1) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  simp [address,reprAt,hi]

theorem Agree.address_eq {c d : Config Q A} (h : Agree c d (idx c.head+1)) :
    address c = address d := by
  obtain ⟨t,p,k⟩ := c
  obtain ⟨u,q,l⟩ := d
  rcases h with ⟨rfl,rfl,hw⟩
  exact congrArg (fun f ↦ (⟨k,p,f⟩ : Address Q A))
    (show (fun i : Fin (idx k+1) ↦ t (cell i.val)) = (fun i ↦ u (cell i.val)) from
      funext fun i ↦ hw i.val i.isLt)

theorem head_recover (T : Table Q A) (c : Config Q A) :
    (T.step c).head - T.move (T.step c).state = c.head := by
  simp [Table.step]

theorem output_address_eq (T : Table Q A) {c d : Config Q A}
    (h : Agree (T.step c) (T.step d) (idx c.head+1)) : address c = address d :=
  (Agree.backward T h (Nat.lt_succ_self _)).address_eq

theorem tail_write (D : Alphabet A) (c : Config Q A) (T : Table Q A) :
    D.tail (T.step c).tape (idx c.head+1) = D.tail c.tape (idx c.head+1) := by
  unfold Alphabet.tail
  apply congrArg Real.ofDigits
  funext i
  apply (D.digits_eq _ _ _).mpr
  apply T.unchanged
  intro h
  have he := congrArg idx h
  rw [idx_cell] at he
  omega

/-- Source and target maps on addresses, with the same parameter on both sides. -/
structure Matching (I : Type) where
  src : I → Beam
  dst : I → Beam
  src_sep : ∀ {i j}, i ≠ j → (src i).Separated (src j)
  dst_sep : ∀ {i j}, i ≠ j → (dst i).Separated (dst j)

variable (D : Alphabet A) (label : Q ↪ ℕ) (ρ : ℝ) (hρ : 0 < ρ) (blank : A) (T : Table Q A)

def source (a : Address Q A) : Beam :=
  beam D label ρ hρ (reprAt blank a) (idx a.1 + 1)

def target (a : Address Q A) : Beam :=
  beam D label ρ hρ (T.step (reprAt blank a)) (idx a.1 + 1)

theorem beam_sep_address {c d : Config Q A} (h : address c ≠ address d) :
    (beam D label ρ hρ c (idx c.head + 1)).Separated
      (beam D label ρ hρ d (idx d.head + 1)) := by
  by_cases he : c.head = d.head
  · rw [← he]
    exact beam_separated D label ρ hρ (fun ha ↦ h ha.address_eq)
  · exact (box_sep label ρ hρ (p := c.state) (q := d.state)
      (Or.inr he)).restrict (D.cylinder_inside _ _) (D.cylinder_inside _ _)

theorem beam_sep_output {c d : Config Q A} (h : address c ≠ address d) :
    (beam D label ρ hρ (T.step c) (idx c.head + 1)).Separated
      (beam D label ρ hρ (T.step d) (idx d.head + 1)) := by
  by_cases he : c.head = d.head
  · rw [← he]
    exact beam_separated D label ρ hρ (fun ha ↦ h (output_address_eq T ha))
  · have hd : (T.step c).state ≠ (T.step d).state ∨ (T.step c).head ≠ (T.step d).head := by
      by_contra! hn
      apply he
      rw [← head_recover T c,hn.1,hn.2,head_recover]
    exact (box_sep label ρ hρ hd).restrict (D.cylinder_inside _ _) (D.cylinder_inside _ _)

def matching : Matching (Address Q A) where
  src := source D label ρ hρ blank
  dst := target D label ρ hρ blank T
  src_sep := by
    intro i j hij
    exact beam_sep_address D label ρ hρ (c := reprAt blank i) (d := reprAt blank j)
      (by simpa using hij)
  dst_sep := by
    intro i j hij
    exact beam_sep_output D label ρ hρ T (c := reprAt blank i) (d := reprAt blank j)
      (by simpa using hij)

theorem source_eq (c : Config Q A) :
    source D label ρ hρ blank (address c) = beam D label ρ hρ c (idx c.head+1) :=
  ((agree_reprAt blank c).beam_eq D label ρ hρ).symm

theorem target_eq (c : Config Q A) :
    target D label ρ hρ blank T (address c) =
      beam D label ρ hρ (T.step c) (idx c.head+1) :=
  (((agree_reprAt blank c).forward T (Nat.lt_succ_self _)).beam_eq D label ρ hρ).symm

theorem matched_points (c : Config Q A) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      height D label ρ c = ((matching D label ρ hρ blank T).src (address c)).point x ∧
      height D label ρ (T.step c) =
        ((matching D label ρ hρ blank T).dst (address c)).point x := by
  refine ⟨_,D.tail_mem c.tape (idx c.head+1),?_⟩
  simp only [matching, source_eq, target_eq]
  refine ⟨height_beam D label ρ hρ c _,?_⟩
  rw [← tail_write D c T]
  exact height_beam D label ρ hρ _ _

theorem affine_update (c : Config Q A) :
    (source D label ρ hρ blank (address c)).send
      (target D label ρ hρ blank T (address c)) (height D label ρ c) =
      height D label ρ (T.step c) := by
  obtain ⟨x,_,h,k⟩ := matched_points D label ρ hρ blank T c
  simp only [matching] at h k
  rw [h,k,Beam.send_point]

end Billiards.Coding
