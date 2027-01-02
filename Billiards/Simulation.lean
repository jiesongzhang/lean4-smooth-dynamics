module

public import Billiards.Branches
public import Billiards.Clock

/-!
# From a geometric realization of the beams to a return map

The explicit interface for the remaining geometric construction is
`BeamReturn`. It mentions only the intervals and the trajectories. No
hypothesis about computation, halting, or periodicity occurs in the interface.
Coordinates are actual Euclidean positions and velocities. The section and
the test rectangle ignore velocity.
-/

@[expose] public section
noncomputable section

namespace Billiards
open Coding Restart

abbrev Point := ℝ × ℝ
abbrev PhasePoint := Point × Point
abbrev Motion := ℝ → PhasePoint → PhasePoint

def launch (y : ℝ) : PhasePoint := ((1/2, y),(-1,0))

theorem launch_injective : Function.Injective launch := by
  intro x y h
  exact congrArg (fun u : PhasePoint ↦ u.1.2) h

def crossingSet (J : Set ℝ) : Set PhasePoint :=
  {p | p.1.1 = 1/2 ∧ p.1.2 ∈ J}

def window (I : Beam) : Set Point :=
  Set.Ioo ((7:ℝ)/16) (9/16) ×ˢ Set.Ioo I.lower I.upper

theorem window_open (I : Beam) : IsOpen (window I) := isOpen_Ioo.prod isOpen_Ioo

theorem mem_window {I : Beam} {y : ℝ} (hy : y ∈ I.body) :
    (launch y).1 ∈ window I := by
  refine ⟨show (1/2:ℝ) ∈ Set.Ioo (7/16) (9/16) from ⟨by norm_num,by norm_num⟩,?_⟩
  change I.left ≤ y ∧ y ≤ I.left + I.width at hy
  change I.lower < y ∧ y < I.upper
  unfold Beam.lower Beam.upper
  constructor <;> linarith [I.pos]

/-- These are the consequences of the parallel-beam proposition used
for the return dynamics. The `strip` hypothesis is restricted to the
open strip W, not to all points with those x-coordinates. -/
structure BeamReturn {I : Type} (M : Matching I) (J : Set ℝ) (φ : Motion) where
  time : I → ℝ
  bound : ℝ
  positive : 0 < bound
  lower : ∀ i, bound ≤ time i
  inside : ∀ i x, x ∈ Set.Icc (0:ℝ) 1 → (M.src i).point x ∈ J
  zero : ∀ y, y ∈ J → φ 0 (launch y) = launch y
  returns : ∀ i x, x ∈ Set.Icc (0:ℝ) 1 → ∀ t : ℝ, 0 ≤ t →
    φ (time i + t) (launch ((M.src i).point x)) = φ t (launch ((M.dst i).point x))
  first : ∀ i x, x ∈ Set.Icc (0:ℝ) 1 → ∀ t : ℝ, 0 < t → t < time i →
    φ t (launch ((M.src i).point x)) ∉ crossingSet J
  strip : ∀ i x, x ∈ Set.Icc (0:ℝ) 1 → ∀ t : ℝ, 0 ≤ t → t < time i →
    let p := (φ t (launch ((M.src i).point x))).1
    p.1 ∈ Set.Ioo (7/16) (9/16) → p.2 ∈ J →
    p.2 = (M.src i).point x ∨ p.2 = (M.dst i).point x

variable {A Q : Type} {D : Alphabet A} {label : Q ↪ ℕ} {ρ : ℝ} {hρ : 0 < ρ}
  {blank : A} {T : Table Q A} {J : Set ℝ} {φ : Motion}

def encode (D : Alphabet A) (label : Q ↪ ℕ) (ρ : ℝ) :=
  launch ∘ height D label ρ

theorem encode_injective (D : Alphabet A) (label : Q ↪ ℕ) (hρ : 0 < ρ) :
    Function.Injective (encode D label ρ) :=
  launch_injective.comp (height_injective D label ρ hρ)

namespace BeamReturn

variable (R : BeamReturn (matching D label ρ hρ blank T) J φ)
include R

theorem height_in_section (c : Config Q A) : height D label ρ c ∈ J := by
  obtain ⟨x,hx,he,_⟩ := matched_points D label ρ hρ blank T c
  rw [he]
  exact R.inside _ _ hx

def clock : ReturnClock T.step φ (encode D label ρ) where
  sectionSet := crossingSet J
  time c := R.time (address c)
  bound := R.bound
  positive := R.positive
  lower c := R.lower _
  starts c := ⟨rfl,R.height_in_section c⟩
  zero c := R.zero _ (R.height_in_section c)
  step := by
    intro c t h
    obtain ⟨x,hx,he,he'⟩ := matched_points D label ρ hρ blank T c
    simp only [encode,Function.comp_apply,he,he']
    exact R.returns _ _ hx _ h
  first := by
    intro c t h hh
    obtain ⟨x,hx,he,_⟩ := matched_points D label ρ hρ blank T c
    simp only [encode,Function.comp_apply,he]
    exact R.first _ _ hx _ h hh

theorem first_return (c : Config Q A) :
    φ (R.time (address c)) (encode D label ρ c) = encode D label ρ (T.step c) ∧
    ∀ t : ℝ, 0 < t → t < R.time (address c) →
        φ t (encode D label ρ c) ∉ crossingSet J := by
  refine ⟨?_,R.clock.first c⟩
  have h := R.clock.step c 0 le_rfl
  rw [add_zero,R.clock.zero] at h
  exact h

theorem periodic (c : Config Q A) :
    (∃ t : ℝ, 0 < t ∧ φ t (encode D label ρ c) = encode D label ρ c) ↔
    ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c :=
  R.clock.periodic_iff (encode_injective D label hρ) c

theorem visit (q : Q) (hq : (stateSlot ρ hρ (label q)).enlarged ⊆ J)
    (c : Config Q A) (hc : c.state ≠ q) :
    (∃ t : ℝ, 0 < t ∧ (φ t (encode D label ρ c)).1 ∈ window (stateSlot ρ hρ (label q))) ↔
    ∃ n : ℕ, (T.step^[n] c).state = q := by
  let G : Set PhasePoint := {p | p.1 ∈ window (stateSlot ρ hρ (label q))}
  refine R.clock.target_iff G (fun d ↦ d.state = q) ?_ ?_ c hc
  · intro d hd
    change d.state = q at hd
    subst q
    exact mem_window (height_state D label ρ hρ d)
  · intro d s hs hlt hg
    let p := (φ s (encode D label ρ d)).1
    have hp : p.2 ∈ (stateSlot ρ hρ (label q)).enlarged := ⟨hg.2.1.le,hg.2.2.le⟩
    have hx : p.1 ∈ Set.Ioo (7/16) (9/16) := hg.1
    obtain ⟨x,hxx,he,he'⟩ := matched_points D label ρ hρ blank T d
    have hh := R.strip (address d) x hxx s hs hlt
    rw [← he,← he'] at hh
    rcases hh hx (hq hp) with h|h
    · left
      apply (height_decodes_state D label ρ hρ d q).mp
      exact h ▸ hp
    · right
      apply (height_decodes_state D label ρ hρ (T.step d) q).mp
      exact h ▸ hp

end BeamReturn
end Billiards
