module

public import Billiards.EntropyFlights
public import Billiards.EntropyChord

/-! # Reading the optical chain as collisions

The direction component of a phase is the normalized chord to the next
vertex. At each cap its change is exactly reflection in the normal given
by the cap fixed point.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Axis E} {ρ : ℝ} {d : ℕ} {x : ℤ → E}

theorem Oval.follow (O : Oval E) {z : E × E} {q : E} (hp : z.1 ∈ frontier O.body)
    (hq : q ∈ frontier O.body) (hl : (1:ℝ)/2 ≤ dist z.1 q)
    (hv : z.2 = dir (q - z.1)) :
    z ∈ O.phases ∧ O.collision z = (q, bounce z.2 (O.normal q)) := by
  have hz : (z.1,q) ∈ O.chords := ⟨⟨hp, hq⟩, hl⟩
  have eq : (z.1, dir (q - z.1)) = z := by rw [← hv]
  refine ⟨⟨(z.1,q), hz, eq⟩, ?_⟩
  have he := O.collision_chord hp hq (O.chord_ne hz)
  rwa [eq, ← hv] at he

section Phase

variable (A : Endpoint e) (B : Endpoint e.opp) (v : E)

theorem phase_cap_velocity (i : ℕ) (hi : i ≤ d) :
    (phase A B ρ d x v (i+1)).2 = -dir (rightLink (A.segment B d) ρ x i) := by
  rw [phase, ite_eq_right (by omega : i+1 ≠ 0),
    ite_eq_right (by omega : i+1 ≠ d+2), Nat.add_sub_cancel]

theorem phase_before (hd : d % 2 = 1) (i : ℕ) (hi : i ≤ d) :
    (phase A B ρ d x v (i+1)).1 - (phase A B ρ d x v i).1 =
      leftLink (A.segment B d) ρ x i := by
  rw [phase_cap A B v i hi, A.prev_link B hd]
  cases i with
  | zero => simp [phase]
  | succ j =>
    rw [phase_cap A B v j (by omega),
      ite_eq_right (by omega : (j.succ : ℤ) ≠ 0), Nat.cast_succ, add_sub_cancel_right]

theorem phase_direction (hd : d % 2 = 1) (i : ℕ) (hi : i < d+2) :
    (phase A B ρ d x v i).2 =
      dir ((phase A B ρ d x v (i+1)).1 - (phase A B ρ d x v i).1) := by
  cases i with
  | zero =>
    rw [phase_before A B v hd 0 (by omega), phase, ite_eq_left rfl, Nat.cast_zero]
  | succ j =>
    rw [phase_cap_velocity A B v j (by omega), phase_cap A B v j (by omega),
      A.next_link B hd, dir_flip (phase A B ρ d x v (j.succ+1)).1]
    by_cases h : j = d
    · subst j
      rw [ite_eq_left rfl, phase, ite_eq_right (by omega : d.succ+1 ≠ 0), ite_eq_left rfl]
    · rw [ite_eq_right (by omega : (j : ℤ) ≠ d), phase_cap A B v j.succ (by omega),
        Nat.cast_succ]

theorem phase_bounce (hd : d % 2 = 1) (hr : |ρ| ≤ 1/1024)
    (hx : Solves (A.segment B d) ρ x) (i : ℕ) (hi : i ≤ d) :
    bounce (phase A B ρ d x v i).2 (x i) = (phase A B ρ d x v (i+1)).2 := by
  rw [phase_direction A B v hd i (by omega), phase_before A B v hd i hi,
    phase_cap_velocity A B v i hi]
  exact (hx.reflection hr i).2.2.2.1

end Phase

end Billiards.Entropy
