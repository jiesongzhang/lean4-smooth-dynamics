module

public import Billiards.Restart

/-!
# Why injectivity of a one-tape step forces local reversibility

The movement of an arbitrary deterministic table can depend on the old
state and scanned symbol. By filling a common output tape in two ways one
proves that an injective global step forces the move to factor through the
new state. The map on local pairs is then itself injective.
-/

@[expose] public section

namespace Billiards.Restart

variable {Q A : Type}

/-- A general deterministic local rule, with no reversibility assumption. -/
structure RawTable (Q A : Type) where
  pair : Q × A → Q × A
  delta : Q × A → ℤ
  unitMove : ∀ p, |delta p| ≤ 1

namespace RawTable

variable (U : RawTable Q A)

def step (c : Config Q A) : Config Q A :=
  let p := (c.state, c.tape c.head)
  ⟨write c.tape c.head (U.pair p).2, (U.pair p).1, c.head + U.delta p⟩

/-- Arrange a predecessor using input pair p, final tape t, and final head 0. -/
def candidate (p : Q × A) (t : ℤ → A) : Config Q A :=
  ⟨write t (-U.delta p) p.2, p.1, -U.delta p⟩

theorem read_candidate (p : Q × A) (t : ℤ → A) :
    ((U.candidate p t).state, (U.candidate p t).tape (U.candidate p t).head) = p := by
  simp [candidate]

theorem step_candidate (p : Q × A) (t : ℤ → A)
    (h : t (-U.delta p) = (U.pair p).2) :
    U.step (U.candidate p t) = ⟨t, (U.pair p).1, 0⟩ := by
  simp [step, candidate, ← h]

/-- Two different incoming moves would give predecessors at distinct cells. -/
theorem displacement (hu : Function.Injective U.step) (p q : Q × A)
    (he : (U.pair p).1 = (U.pair q).1) :
    U.delta p = U.delta q := by
  by_contra hd
  let t : ℤ → A := fun i => if i = -U.delta p then (U.pair p).2 else (U.pair q).2
  have hq : -U.delta q ≠ -U.delta p := by omega
  have ep := U.step_candidate p t (by simp [t])
  have eq := U.step_candidate q t (by simp [t, hq])
  rw [he] at ep
  have h := congrArg Config.head (hu (eq.trans ep.symm))
  exact hq h

/-- When the destination pair agrees, a constant output tape suffices. -/
theorem pair_injective (hu : Function.Injective U.step) :
    Function.Injective U.pair := by
  intro p q he
  let t : ℤ → A := fun _ => (U.pair p).2
  have ep := U.step_candidate p t rfl
  have eq := U.step_candidate q t (by simp [t, he])
  rw [he] at ep
  have h := hu (ep.trans eq.symm)
  calc
    p = _ := (U.read_candidate p t).symm
    _ = q := by rw [h, U.read_candidate]

/-- Normalization retains the very same pair update and movement.
The symbol a is used only to select an incoming rule for each state. -/
theorem normalize [Finite Q] [Finite A] (a : A) (hu : Function.Injective U.step) :
    ∃ T : Table Q A, (∀ p, T.pair p = U.pair p) ∧
      (∀ p, T.move (U.pair p).1 = U.delta p) ∧ T.step = U.step := by
  let e := Equiv.ofBijective U.pair (U.pair_injective hu).bijective_of_finite
  let d : Q → ℤ := fun q => U.delta (e.symm (q, a))
  have hm (p : Q × A) : d (U.pair p).1 = U.delta p := by
    apply U.displacement hu
    change (e (e.symm ((U.pair p).1, a))).1 = (U.pair p).1
    rw [e.apply_symm_apply]
  let T : Table Q A := ⟨e, d, fun q => U.unitMove (e.symm (q, a))⟩
  refine ⟨T, fun _ => rfl, hm, ?_⟩
  funext c
  change Config.mk _ _ (c.head + d (U.pair (c.state, c.tape c.head)).1) = _
  rw [hm]
  rfl

theorem reversible_iff [Finite Q] [Finite A] (a : A) :
    Function.Injective U.step ↔ ∃ T : Table Q A, T.step = U.step := by
  constructor
  · intro h
    obtain ⟨T, _, _, e⟩ := U.normalize a h
    exact ⟨T, e⟩
  · rintro ⟨T, e⟩
    rw [← e]
    exact T.bijective.1

end RawTable

end Billiards.Restart
