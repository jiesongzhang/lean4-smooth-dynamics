module

public import Billiards.RestartScan
public import Billiards.RestartDouble
public import Billiards.RestartEscape

/-!
# The history simulation reaches the sink exactly when the original does

The key invariant is a strict gap of two cells between the current work
head and the end marker at each instruction boundary. This leaves room
for one rightward move before the marker advances. All the extra states
visited in both scans differ from the terminal state.
-/

@[expose] public section

namespace Billiards.Restart.History

open Control

variable {Q A : Type}
variable {U : RawTable (Option Q) A} {T : Machine Q A}

/-- State at the beginning of a complete instruction. -/
def pack (c : Config (Option Q) A) (h : Hist Q A) : Point Q A :=
  ⟨clean c.tape h, core c.state, c.head⟩

@[simp] theorem pack_eq_none (c : Config (Option Q) A) (h : Hist Q A) :
    (pack c h).state = none ↔ c.state = none := core_eq_none _

namespace Implements

variable (I : Implements U T)
include I

theorem seek_leg (w : Work A) (h : Hist Q A) (p : Record Q A) (k m : ℤ)
    (g : Good h m) (i : ℤ) (hki : k < i) (him : i ≤ m) :
    Leg T ⟨tagged w h k, some (seek p), i⟩
      ⟨tagged w (saved h m p) k, some (advance (U.pair p).1), m + 1⟩ := by
  generalize he : (m - i).toNat = n
  induction n generalizing i with
  | zero =>
    have : i = m := by omega
    subst i
    exact Leg.one (I.save_step w h p k m hki g.marker)
  | succ n ih =>
    have hi : i ≠ m := by omega
    obtain ⟨z, hz⟩ := g.other i hi
    exact (Leg.one (I.right_step w h p k i hki.ne' hz)).join (by simp)
      (ih (i + 1) (by omega) (by omega) (by omega))

theorem rewind_leg (w : Work A) (h : Hist Q A) (r : Option Q) (k m : ℤ)
    (g : Good h m) (i : ℤ) (hki : k ≤ i) (him : i < m) :
    Leg T ⟨tagged w h k, some (rewind r), i⟩ ⟨clean w h, core r, k⟩ := by
  generalize he : (i - k).toNat = n
  induction n generalizing i with
  | zero =>
    have : i = k := by omega
    subst i
    exact Leg.one (I.finish_step w h r k)
  | succ n ih =>
    have hi : i ≠ k := by omega
    obtain ⟨z, hz⟩ := g.other i him.ne
    exact (Leg.one (I.left_step w h r k i hi hz)).join (by simp)
      (ih (i - 1) (by omega) (by omega) (by omega))

/-- One ordinary instruction is a positive finite path in the completed
reversible table. Its projection on the work tape, state and head is exact. -/
theorem simulate (c : Config (Option Q) A) (h : Hist Q A) (m : ℤ)
    (g : Good h m) (gap : c.head + 2 ≤ m) :
    ∃ h' : Hist Q A, Good h' (m + 1) ∧ (U.step c).head + 2 ≤ m + 1 ∧
      Leg T (pack c h) (pack (U.step c) h') := by
  let p := (c.state, c.tape c.head)
  let w := write c.tape c.head (U.pair p).2
  let k := c.head + U.delta p
  have hk : k < m := by
    have le := (abs_le.mp (U.unitMove p)).2
    unfold k
    omega
  refine ⟨bumped h m p, g.next p, ?_, ?_⟩
  · change k + 2 ≤ m + 1
    omega
  · have e₁ := Leg.one (I.exec_step c.tape h c.state c.head)
    have e₂ := Leg.one (I.flag_step w h p k)
    have e₃ := I.seek_leg w h p k m g (k + 1) (by omega) (by omega)
    have e₄ := Leg.one (I.put_step w h p k m hk g)
    have e₅ := I.rewind_leg w (bumped h m p) (U.pair p).1 k (m + 1) (g.next p) m
      (by omega) (by omega)
    exact e₁.join (by simp) (e₂.join (by simp) (e₃.join (by simp) (e₄.join (by simp) e₅)))

/-- No simulated instruction can introduce an extra visit to the sink.
The converse direction uses induction on *physical* instruction count. -/
theorem simulation_halts (c : Config (Option Q) A) (h : Hist Q A) (m : ℤ)
    (g : Good h m) (gap : c.head + 2 ≤ m) :
    (∃ n : ℕ, 0 < n ∧ (U.step^[n] c).state = none) ↔ T.halts (pack c h) := by
  constructor
  · rintro ⟨n, hn, hit⟩
    induction n generalizing c h m with
    | zero => omega
    | succ n ih =>
      obtain ⟨h', g', gap', a, ha, ea, _⟩ := I.simulate c h m g gap
      by_cases sink : (U.step c).state = none
      · exact ⟨a, ha, by rw [ea]; exact (pack_eq_none _ _).mpr sink⟩
      · rw [Function.iterate_succ_apply] at hit
        have hn' : 0 < n := by
          cases n with
          | zero => exact (sink hit).elim
          | succ j => omega
        obtain ⟨j, hj, hj'⟩ := ih (U.step c) h' (m + 1) g' gap' hn' hit
        exact ⟨j + a, by omega, by rw [Function.iterate_add_apply, ea]; exact hj'⟩
  · rintro ⟨n, hn, hit⟩
    induction n using Nat.strong_induction_on generalizing c h m with
    | ind n ih =>
      obtain ⟨h', g', gap', a, ha, ea, ia⟩ := I.simulate c h m g gap
      rcases lt_trichotomy n a with lt | eq | gt
      · exact (ia n hn lt hit).elim
      · rw [eq, ea] at hit
        exact ⟨1, by decide, (pack_eq_none _ _).mp hit⟩
      · rw [show n = (n - a) + a by omega, Function.iterate_add_apply, ea] at hit
        obtain ⟨j, hj, ej⟩ :=
          ih (n - a) (by omega) (U.step c) h' (m + 1) g' gap' (by omega) hit
        exact ⟨j + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

end Implements

def initial (w : Work A) : Config (Option Q) A := ⟨w, none, 0⟩

def emptyLog (i : ℤ) : Log Q A := if i = 2 then none else some none

theorem good_empty : Good (emptyLog (Q := Q) (A := A)) 2 := by
  constructor
  · simp [emptyLog]
  · intro i hi
    exact ⟨none, by simp [emptyLog, hi]⟩
  · intro i hi
    simp [emptyLog, hi.ne']

/-- The initial tape has two additional tracks, both blank except at
cell 2 on the history track. This map uses no future computation. -/
def seed (w : Work A) : Point Q A := pack (initial w) emptyLog

def starts (w : Work A) : Config (Phase (Control Q A)) (Glyph Q A) :=
  Table.enter (seed w)

def halts (U : RawTable (Option Q) A) (w : Work A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (U.step^[n] (initial w)).state = none

theorem finite_starts (w : Work A) (blank : A)
    (hw : (initial (Q := Q) w).finiteTape blank) :
    (starts (Q := Q) w).finiteTape (blank, some none, false) := by
  obtain ⟨N, hN⟩ := hw
  refine ⟨N + 2, ?_⟩
  intro i hi
  have hi' : i ≠ 2 := by omega
  have e : w i = blank := hN i (by omega)
  change (w i, emptyLog i, false) = (blank, some none, false)
  simp [e, emptyLog, hi']

theorem Implements.halts_iff (I : Implements U T) (w : Work A) :
    halts U w ↔ T.halts (seed w) :=
  I.simulation_halts (initial w) emptyLog 2 good_empty (by simp [initial])

theorem Implements.reaches_mark (I : Implements U T) (w : Work A) :
    halts U w ↔ ∃ n : ℕ, (T.restart.step^[n] (starts w)).state = Phase.mark :=
  (I.halts_iff w).trans (T.halts_iff_mark _)

theorem Implements.periodic (I : Implements U T) (w : Work A) :
    halts U w ↔ ∃ n : ℕ, 0 < n ∧ T.restart.step^[n] (starts w) = starts w :=
  (I.halts_iff w).trans (T.halts_iff_periodic _ rfl)

theorem Implements.escapes [Fintype Q] [Fintype A] (I : Implements U T) (w : Work A) :
    ¬ halts U w ↔ ∀ N k : ℕ, ∃ n : ℕ, k ≤ n ∧ N < (T.restart.step^[n] (starts w)).head.natAbs :=
  (not_congr (I.periodic w)).trans (T.restart.escape_iff_nonperiodic _).symm

/-- The same total one-tape machine and the same inputs give the two
decision problems. No injectivity assumption on U is required. -/
theorem reversible_simulator [Fintype Q] [Fintype A] (U : RawTable (Option Q) A) :
    ∃ T : Table (Phase (Control Q A)) (Glyph Q A), ∀ w : Work A,
      (halts U w ↔ ∃ n : ℕ, (T.step^[n] (starts w)).state = Phase.mark) ∧
      (halts U w ↔ ∃ n : ℕ, 0 < n ∧ T.step^[n] (starts w) = starts w) := by
  obtain ⟨T, I⟩ := exists_completion U
  exact ⟨T.restart, fun w => ⟨I.reaches_mark w, I.periodic w⟩⟩

end Billiards.Restart.History
