module

public import Billiards.Restart
public import Billiards.Digits
public import Billiards.Intervals

/-!
# The launch height

Each state has its own interval. Within a state the index of the head
selects a geometric slot, and the tape specifies a point of that slot.
-/

@[expose] public section
noncomputable section
namespace Billiards.Coding

open Billiards.Restart
variable {A Q : Type} (D : Alphabet A) (label : Q ↪ ℕ) (ρ : ℝ)

def height (c : Config Q A) : ℝ :=
  4 * ((label c.state : ℝ) + 1) * ρ + ρ * (slot (idx c.head)).point (D.tape c.tape)

def box (hρ : 0 < ρ) (q : Q) (k : ℤ) : Beam :=
  (stateSlot ρ hρ (label q)).sub (slot (idx k))

theorem height_box (hρ : 0 < ρ) (c : Config Q A) :
    height D label ρ c = (box label ρ hρ c.state c.head).point (D.tape c.tape) := by
  rw [box, Beam.sub_point]
  rfl

theorem height_mem (hρ : 0 < ρ) (c : Config Q A) :
    height D label ρ c ∈ (box label ρ hρ c.state c.head).body := by
  rw [height_box D label ρ hρ c]
  exact Beam.point_mem _ (D.tape_mem _)

theorem height_state (hρ : 0 < ρ) (c : Config Q A) :
    height D label ρ c ∈ (stateSlot ρ hρ (label c.state)).body :=
  Beam.point_mem _ (Beam.point_unit _ (slot_inside _) (D.tape_mem c.tape))

theorem height_decodes_state (hρ : 0 < ρ) (c : Config Q A) (q : Q) :
    height D label ρ c ∈ (stateSlot ρ hρ (label q)).enlarged ↔ c.state = q := by
  constructor
  · intro h
    by_contra hn
    have sep := state_separated hρ (label.injective.ne hn)
    exact Set.disjoint_left.mp sep.disjoint
      (Beam.mem_enlarged _ (height_state D label ρ hρ c)) h
  · rintro rfl
    exact Beam.mem_enlarged _ (height_state D label ρ hρ c)

theorem box_sep (hρ : 0 < ρ) {p q : Q} {k l : ℤ}
    (h : p ≠ q ∨ k ≠ l) :
    (box label ρ hρ p k).Separated (box label ρ hρ q l) := by
  by_cases hp : p = q
  · subst q
    have he : idx k ≠ idx l := fun eq ↦ h.resolve_left (not_not.mpr rfl)
      (by simpa using congrArg cell eq)
    exact Beam.sub_separated _ (slot_separated he)
  · exact (state_separated hρ (label.injective.ne hp)).restrict
      (slot_inside _) (slot_inside _)

theorem height_injective (hρ : 0 < ρ) : Function.Injective (height D label ρ) := by
  intro c d h
  have same : c.state = d.state ∧ c.head = d.head := by
    by_contra hn
    have hd : c.state ≠ d.state ∨ c.head ≠ d.head := by
      by_cases he : c.state = d.state
      · exact Or.inr (fun hh ↦ hn ⟨he,hh⟩)
      · exact Or.inl he
    exact (box_sep label ρ hρ hd).ne (height_mem D label ρ hρ c)
      (height_mem D label ρ hρ d) h
  rw [height_box D label ρ hρ c, height_box D label ρ hρ d, same.1, same.2] at h
  have ht := D.tape_injective ((box label ρ hρ d.state d.head).point_injective h)
  cases c
  cases d
  simp only [Config.mk.injEq]
  exact ⟨ht,same⟩

theorem height_tail (hρ : 0 < ρ) (c c' : Config Q A) (L : ℕ)
    (hq : c.state = c'.state) (hk : c.head = c'.head)
    (ht : ∀ k : ℤ, k.natAbs ≤ L → c.tape k = c'.tape k) :
    |height D label ρ c - height D label ρ c'| ≤ ρ * ((D.base : ℝ) ^ (2 * L + 1))⁻¹ := by
  let I := slot (idx c'.head)
  have hp : I.width ≤ 1 := by
    have h := slot_inside (idx c'.head)
    exact le_trans (le_add_of_nonneg_left h.1) h.2
  have e : height D label ρ c - height D label ρ c' =
      ρ * (I.width * (D.tape c.tape - D.tape c'.tape)) := by
    simp only [height,hq,hk,Beam.point,I]
    ring
  rw [e,abs_mul,abs_mul,abs_of_pos hρ,abs_of_pos I.pos]
  apply mul_le_mul_of_nonneg_left _ hρ.le
  exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans (D.tape_tail _ _ _ ht)

end Billiards.Coding
