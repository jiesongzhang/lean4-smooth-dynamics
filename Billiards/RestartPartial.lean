module

public import Billiards.RestartHistory

/-!
# Completion of a partial reversible one-tape table

A subset of the state-symbol pairs specifies the defined instructions.
Outside this subset the entries of the raw table are irrelevant. Global
injectivity on configurations with a defined instruction suffices for
completion, including the case of states with no incoming instructions.
-/

@[expose] public section

namespace Billiards.Restart.RawTable

variable {Q A : Type} (U : RawTable Q A) (D : Set (Q × A))

def legal (D : Set (Q × A)) : Set (Config Q A) :=
  {c | (c.state, c.tape c.head) ∈ D}

theorem legal_candidate {p : Q × A} (hp : p ∈ D) (t : ℤ → A) :
    U.candidate p t ∈ legal D := by
  change ((U.candidate p t).state, (U.candidate p t).tape (U.candidate p t).head) ∈ D
  rw [U.read_candidate]
  exact hp

variable (hu : Set.InjOn U.step (legal D))
include hu

theorem partial_displacement {p r : Q × A} (hp : p ∈ D) (hr : r ∈ D)
    (he : (U.pair p).1 = (U.pair r).1) :
    U.delta p = U.delta r := by
  by_contra hd
  let t : ℤ → A := fun i => if i = -U.delta p then (U.pair p).2 else (U.pair r).2
  have hn : -U.delta r ≠ -U.delta p := by omega
  have ep := U.step_candidate p t (by simp [t])
  have er := U.step_candidate r t (by simp [t, hn])
  rw [he] at ep
  exact hn (congrArg Config.head (hu (U.legal_candidate D hr t)
    (U.legal_candidate D hp t) (er.trans ep.symm)))

theorem partial_pair_injective : Set.InjOn U.pair D := by
  intro p hp r hr he
  let t : ℤ → A := fun _ => (U.pair p).2
  have ep := U.step_candidate p t rfl
  have er := U.step_candidate r t (by simp [t, he])
  rw [he] at ep
  have h := hu (U.legal_candidate D hp t) (U.legal_candidate D hr t) (ep.trans er.symm)
  calc
    p = _ := (U.read_candidate p t).symm
    _ = r := by rw [h, U.read_candidate]

theorem incoming_moves (q : Q) :
    ∃ d : ℤ, |d| ≤ 1 ∧ ∀ p ∈ D, (U.pair p).1 = q → d = U.delta p := by
  by_cases h : ∃ p ∈ D, (U.pair p).1 = q
  · obtain ⟨p, hp, he⟩ := h
    exact ⟨U.delta p, U.unitMove p, fun r hr e =>
      U.partial_displacement D hu hp hr (he.trans e.symm)⟩
  · exact ⟨0, by simp, fun r hr e => (h ⟨r, hr, e⟩).elim⟩

/-- The chosen extension preserves both the written pair and the head
move on every defined local instruction. -/
theorem partial_normalize [Finite Q] [Finite A] :
    ∃ T : Table Q A, (∀ p ∈ D, T.pair p = U.pair p ∧ T.move (U.pair p).1 = U.delta p) ∧
      Set.EqOn T.step U.step (legal D) := by
  have h : Function.Injective (fun p : D => U.pair p) := by
    intro p r e
    exact Subtype.ext (U.partial_pair_injective D hu p.property r.property e)
  obtain ⟨e, he⟩ := extend_pairs (fun p : D => p.val) _ Subtype.val_injective h
  choose d hd hd' using U.incoming_moves D hu
  let T : Table Q A := ⟨e, d, hd⟩
  have agree (p : Q × A) (hp : p ∈ D) :
      T.pair p = U.pair p ∧ T.move (U.pair p).1 = U.delta p :=
    ⟨he ⟨p, hp⟩, hd' _ p hp rfl⟩
  refine ⟨T, agree, ?_⟩
  intro c hc
  obtain ⟨hp, hm⟩ := agree (c.state, c.tape c.head) hc
  simp only [Table.step, RawTable.step, hp, hm]

/-- The endpoint may be a halting configuration, since legality is
required only at the strictly earlier times. -/
theorem partial_run [Finite Q] [Finite A] :
    ∃ T : Table Q A, ∀ c : Config Q A, ∀ n : ℕ,
      (∀ i < n, U.step^[i] c ∈ legal D) → T.step^[n] c = U.step^[n] c := by
  obtain ⟨T, _, h⟩ := U.partial_normalize D hu
  refine ⟨T, fun c n => ?_⟩
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro hn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun i hi => hn i (by omega))]
    exact h (hn n (by omega))

end Billiards.Restart.RawTable
