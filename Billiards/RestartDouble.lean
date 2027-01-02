module

public import Billiards.Restart

/-!
# Restarting the same computation

The normalized table has states `Option R`. In its domain `none` means the
source state and in its range `none` means the terminal state. A visit to
the terminal state means a *positive* return of the label to `none`.

The construction below doubles the ordinary states, makes the terminal
state observable, and reverses the computation at that mark. Every
transition is a single write followed by one move, including the reversal.
-/

@[expose] public section

namespace Billiards.Restart

variable {R A : Type}

/-- A forward source or ordinary state, the marked sink, or a backward
state. The backward copy of the sink is the turning state. -/
inductive Phase (R : Type) where
  | entry : Option R → Phase R
  | mark : Phase R
  | back : Option R → Phase R
  deriving DecidableEq

namespace Phase

instance [Finite R] : Finite (Phase R) := by
  let f : Option (Bool × Option R) → Phase R
    | none => mark
    | some (false, q) => entry q
    | some (true, q) => back q
  have hf : Function.Surjective f := by
    intro x
    cases x with
    | entry q => exact ⟨some (false, q), rfl⟩
    | mark => exact ⟨none, rfl⟩
    | back q => exact ⟨some (true, q), rfl⟩
  exact Finite.of_surjective f hf

/-- Range embedding for the forward local permutation. -/
def arrive : Option R → Phase R
  | none => mark
  | some q => entry (some q)

/-- Range embedding for the inverse local permutation. -/
def restored : Option R → Phase R
  | none => entry none
  | some q => back (some q)

/-- Reversal interchanges the two copies and fixes the source. -/
def flip : Phase R → Phase R
  | entry q => restored q
  | mark => back none
  | back q => arrive q

@[simp] theorem flip_arrive (q : Option R) : flip (arrive q) = back q := by
  cases q <;> rfl

@[simp] theorem flip_restored (q : Option R) : flip (restored q) = entry q := by
  cases q <;> rfl

@[simp] theorem flip_flip (q : Phase R) : flip (flip q) = q := by
  cases q with
  | entry q => exact flip_restored q
  | mark => rfl
  | back q => exact flip_arrive q

@[simp] theorem arrive_eq_mark (q : Option R) : arrive q = mark ↔ q = none := by
  cases q <;> simp [arrive]

@[simp] theorem arrive_ne_start (q : Option R) : arrive q ≠ entry none := by
  cases q <;> simp [arrive]

end Phase

namespace Table

open Phase

variable (P : Table (Option R) A)

/-- Forward instructions use the pair permutation. Backward instructions
use its inverse, at the cell written at the preceding forward step. -/
def restartPair : Phase R × A → Phase R × A
  | (entry q, a) => (arrive (P.pair (q, a)).1, (P.pair (q, a)).2)
  | (mark, a) => (back none, a)
  | (back q, a) => (restored (P.pair.symm (q, a)).1, (P.pair.symm (q, a)).2)

def flipPair (p : Phase R × A) : Phase R × A := (Phase.flip p.1, p.2)

@[simp] theorem flipPair_flipPair (p : Phase R × A) : flipPair (flipPair p) = p := by
  simp [flipPair]

/-- The local inverse identity, including the two special states. -/
theorem restartPair_reversal (p : Phase R × A) :
    P.restartPair (flipPair (P.restartPair p)) = flipPair p := by
  rcases p with ⟨q, a⟩
  cases q with
  | entry q =>
    change P.restartPair (Phase.flip (arrive (P.pair (q, a)).1), (P.pair (q, a)).2) =
      (restored q, a)
    rw [flip_arrive]
    simp [restartPair]
  | mark => rfl
  | back q =>
    change P.restartPair
      (Phase.flip (restored (P.pair.symm (q, a)).1), (P.pair.symm (q, a)).2) =
      (arrive q, a)
    rw [flip_restored]
    simp [restartPair]

/-- The inverse is obtained by exchanging the copies before and after
one application of the local rule. -/
def restartPerm : Equiv.Perm (Phase R × A) where
  toFun := P.restartPair
  invFun := fun p => flipPair (P.restartPair (flipPair p))
  left_inv p := by
    change flipPair (P.restartPair (flipPair (P.restartPair p))) = p
    rw [P.restartPair_reversal, flipPair_flipPair]
  right_inv p := by rw [P.restartPair_reversal, flipPair_flipPair]

def restartMove : Phase R → ℤ
  | entry none => 0
  | entry (some q) => P.move (some q)
  | mark => P.move none
  | back q => -P.move q

@[simp] theorem restartMove_arrive (q : Option R) :
    P.restartMove (arrive q) = P.move q := by
  cases q <;> rfl

@[simp] theorem restartMove_flip (q : Phase R) :
    P.restartMove (Phase.flip q) = -P.restartMove q := by
  cases q with
  | entry q => cases q <;> simp [Phase.flip, restored, restartMove]
  | mark => simp [Phase.flip, restartMove]
  | back q => cases q <;> simp [Phase.flip, arrive, restartMove]

/-- The total restarted transition table. -/
def restart : Table (Phase R) A where
  pair := P.restartPerm
  move := P.restartMove
  unitMove := by
    intro q
    cases q with
    | entry q =>
      cases q with
      | none => simp [restartMove]
      | some r => exact P.unitMove (some r)
    | mark => exact P.unitMove none
    | back q => simpa [restartMove] using P.unitMove q

@[simp] theorem restart_apply (p : Phase R × A) : P.restart.pair p = P.restartPair p := rfl

@[simp] theorem restart_move (q : Phase R) : P.restart.move q = P.restartMove q := rfl

/-- The reversing involution on the configuration space must also correct
the head coordinate. Reversing just the state would read the wrong cell. -/
def mirror (c : Config (Phase R) A) : Config (Phase R) A :=
  ⟨c.tape, Phase.flip c.state, c.head - P.restartMove c.state⟩

@[simp] theorem mirror_mirror (c : Config (Phase R) A) : P.mirror (P.mirror c) = c := by
  cases c
  simp [mirror]

theorem step_mirror_step (c : Config (Phase R) A) :
    P.restart.step (P.mirror (P.restart.step c)) = P.mirror c := by
  have h (p : Phase R × A) :
      P.restartPair (Phase.flip (P.restartPair p).1, (P.restartPair p).2) =
        (Phase.flip p.1, p.2) :=
    P.restartPair_reversal p
  cases c
  simp [step, mirror, h, sub_eq_add_neg]

/-- Cancellation works for every finite orbit segment, even illegal inputs. -/
theorem iterate_mirror_iterate (c : Config (Phase R) A) (n : ℕ) :
    P.restart.step^[n] (P.mirror (P.restart.step^[n] c)) = P.mirror c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      _ = P.restart.step^[n] (P.restart.step (P.mirror (P.restart.step (P.restart.step^[n] c)))) := by
        rw [Function.iterate_succ_apply' P.restart.step n c, Function.iterate_succ_apply]
      _ = _ := by rw [P.step_mirror_step, ih]

theorem mirror_start (c : Config (Phase R) A) (hc : c.state = entry none) :
    P.mirror c = c := by
  rcases c with ⟨t, q, k⟩
  change q = entry none at hc
  subst q
  simp [mirror, Phase.flip, restored, restartMove]

theorem step_mark (c : Config (Phase R) A) (hc : c.state = mark) :
    P.restart.step c = P.mirror c := by
  rcases c with ⟨t, q, k⟩
  change q = mark at hc
  subst q
  simp [step, mirror, restartPair, Phase.flip, restartMove, sub_eq_add_neg]

/-- All visits to the marked state give an exact return on the full tape. -/
theorem return_after_mark (c : Config (Phase R) A) (hc : c.state = entry none)
    (n : ℕ) (hn : (P.restart.step^[n] c).state = mark) :
    P.restart.step^[2 * n + 1] c = c := by
  rw [show 2 * n + 1 = n + (n + 1) by omega, Function.iterate_add_apply,
    Function.iterate_succ_apply' P.restart.step n, P.step_mark _ hn, P.iterate_mirror_iterate,
    P.mirror_start _ hc]

/-- Encode a configuration just before a forward instruction. -/
def enter (c : Config (Option R) A) : Config (Phase R) A :=
  ⟨c.tape, entry c.state, c.head⟩

/-- Encode the same configuration on the output side of an instruction. -/
def exitConfig (c : Config (Option R) A) : Config (Phase R) A :=
  ⟨c.tape, arrive c.state, c.head⟩

theorem step_enter (c : Config (Option R) A) :
    P.restart.step (enter c) = exitConfig (P.step c) := by
  simp [step, enter, exitConfig, restartPair]

theorem exit_eq_enter (c : Config (Option R) A) (h : c.state ≠ none) :
    exitConfig c = enter c := by
  rcases c with ⟨t, q, k⟩
  cases q <;> simp_all [exitConfig, enter, arrive]

/-- Until the first visit to the sink, the restarted machine simulates
the given table one instruction at a time. This is equality of the entire
configurations after relabelling, including the work tape and the head. -/
theorem forward_prefix (c : Config (Option R) A) (n : ℕ) (hn : 0 < n)
    (h : ∀ j : ℕ, 0 < j → j < n → (P.step^[j] c).state ≠ none) :
    P.restart.step^[n] (enter c) = exitConfig (P.step^[n] c) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' P.step]
    by_cases hn' : n = 0
    · subst n
      exact P.step_enter c
    · have hpos : 0 < n := by omega
      rw [ih hpos (fun j hj hlt => h j hj (by omega)),
        exit_eq_enter _ (h n hpos (by omega)), P.step_enter]

/-- A positive visit to the distinguished output label. -/
def halts (c : Config (Option R) A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (P.step^[n] c).state = none

theorem halts_iff_mark (c : Config (Option R) A) :
    P.halts c ↔ ∃ n : ℕ, (P.restart.step^[n] (enter c)).state = mark := by
  classical
  unfold halts
  constructor
  · intro h
    let n := Nat.find h
    have hn : 0 < n ∧ (P.step^[n] c).state = none := Nat.find_spec h
    have before : ∀ j : ℕ, 0 < j → j < n → (P.step^[j] c).state ≠ none := by
      intro j hj hlt he
      exact Nat.find_min h hlt ⟨hj, he⟩
    refine ⟨n, ?_⟩
    rw [P.forward_prefix c n hn.1 before]
    exact (arrive_eq_mark _).mpr hn.2
  · rintro ⟨n, hn⟩
    by_contra h
    have before : ∀ j : ℕ, 0 < j → j < n → (P.step^[j] c).state ≠ none :=
      fun j hj _ he => h ⟨j, hj, he⟩
    have hpos : 0 < n := by
      cases n with
      | zero => simp [enter] at hn
      | succ n => omega
    rw [P.forward_prefix c n hpos before] at hn
    exact h ⟨n, hpos, (arrive_eq_mark _).mp hn⟩

theorem start_not_revisited (c : Config (Option R) A) (hc : c.state = none)
    (n : ℕ) (hn : 0 < n)
    (h : ∀ j : ℕ, 0 < j → j < n → (P.step^[j] c).state ≠ none) :
    P.restart.step^[n] (enter c) ≠ enter c := by
  rw [P.forward_prefix c n hn h]
  intro he
  have hh := congrArg Config.state he
  change arrive (P.step^[n] c).state = entry c.state at hh
  rw [hc] at hh
  exact arrive_ne_start _ hh

/-- The same initial configurations give both reductions. -/
theorem halts_iff_periodic (c : Config (Option R) A) (hc : c.state = none) :
    P.halts c ↔ ∃ n : ℕ, 0 < n ∧ P.restart.step^[n] (enter c) = enter c := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (P.halts_iff_mark c).mp h
    exact ⟨2 * n + 1, by omega, P.return_after_mark _ (by simp [enter, hc]) n hn⟩
  · rintro ⟨n, hn, he⟩
    by_contra h
    exact P.start_not_revisited c hc n hn (fun j hj _ e => h ⟨j, hj, e⟩) he

theorem mark_iff_periodic (c : Config (Option R) A) (hc : c.state = none) :
    (∃ n : ℕ, (P.restart.step^[n] (enter c)).state = mark) ↔
      ∃ n : ℕ, 0 < n ∧ P.restart.step^[n] (enter c) = enter c :=
  (P.halts_iff_mark c).symm.trans (P.halts_iff_periodic c hc)

/-- The first sink visit at time n gives the *least* period 2n+1. -/
theorem least_return (c : Config (Option R) A) (hc : c.state = none)
    (n : ℕ) (hn : 0 < n) (hit : (P.step^[n] c).state = none)
    (before : ∀ j : ℕ, 0 < j → j < n → (P.step^[j] c).state ≠ none) :
    P.restart.step^[2 * n + 1] (enter c) = enter c ∧
      ∀ k : ℕ, 0 < k → k < 2 * n + 1 → P.restart.step^[k] (enter c) ≠ enter c := by
  have hm : (P.restart.step^[n] (enter c)).state = mark := by
    rw [P.forward_prefix c n hn before]
    exact (arrive_eq_mark _).mpr hit
  have ret := P.return_after_mark (enter c) (by simp [enter, hc]) n hm
  refine ⟨ret, ?_⟩
  intro k hk hlt he
  have short : ∀ j : ℕ, 0 < j → j ≤ n → P.restart.step^[j] (enter c) ≠ enter c :=
    fun j hj hj' => P.start_not_revisited c hc j hj (fun i hi hi' => before i hi (by omega))
  by_cases hkn : k ≤ n
  · exact short k hk hkn he
  · let j := 2 * n + 1 - k
    have sum : 2 * n + 1 = j + k := by unfold j; omega
    rw [sum, Function.iterate_add_apply, he] at ret
    exact short j (by omega) (by omega) ret

end Table
end Billiards.Restart
