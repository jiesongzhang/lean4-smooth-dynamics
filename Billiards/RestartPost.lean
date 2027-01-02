module

public import Billiards.RestartLocal
public import Billiards.RestartEscape
public import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# From Mathlib's Post–Turing machines to absolute heads

The alphabet is unchanged. The active labels are restricted to a finite
support closed under all instructions. An extra label starts the machine
and detects termination, so a positive return to that label is the
halting test used by the reversible history simulator.
-/

@[expose] public section

namespace Billiards.Restart.Post

open Turing StateTransition

variable {Q A : Type}

def pause (U : RawTable (Option Q) A) (x : Config (Option Q) A) :
    Option (Config (Option Q) A) :=
  match (U.step x).state with
  | none => none
  | some _ => some (U.step x)

theorem pause_none (U : RawTable (Option Q) A) (x : Config (Option Q) A) :
    pause U x = none ↔ (U.step x).state = none := by
  unfold pause
  cases (U.step x).state <;> simp

theorem pause_some (U : RawTable (Option Q) A) (x : Config (Option Q) A)
    (h : (U.step x).state ≠ none) : pause U x = some (U.step x) := by
  unfold pause
  cases he : (U.step x).state with
  | none => exact (h he).elim
  | some _ => rfl

theorem pause_reaches {U : RawTable (Option Q) A} {x y : Config (Option Q) A}
    (h : StateTransition.Reaches (pause U) x y) :
    ∃ n : ℕ, U.step^[n] x = y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail b c _ step ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', hn]
    change pause U b = some c at step
    have hb : (U.step b).state ≠ none := by
      intro he
      rw [(pause_none _ _).mpr he] at step
      contradiction
    rw [pause_some _ _ hb] at step
    exact Option.some.inj step

theorem pause_dom (U : RawTable (Option Q) A) (x : Config (Option Q) A) :
    (StateTransition.eval (pause U) x).Dom ↔
      ∃ n : ℕ, 0 < n ∧ (U.step^[n] x).state = none := by
  constructor
  · intro h
    let y := (StateTransition.eval (pause U) x).get h
    have hy : y ∈ StateTransition.eval (pause U) x := ⟨h, rfl⟩
    obtain ⟨hr, hs⟩ := StateTransition.mem_eval.mp hy
    obtain ⟨n, hn⟩ := pause_reaches hr
    exact ⟨n + 1, by omega, by rw [Function.iterate_succ_apply', hn]; exact (pause_none _ _).mp hs⟩
  · rintro ⟨n, hn, he⟩
    induction n generalizing x with
    | zero => omega
    | succ n ih =>
      by_cases isFinal : (U.step x).state = none
      · have hx : x ∈ StateTransition.eval (pause U) x :=
          StateTransition.mem_eval.mpr ⟨.refl, (pause_none _ _).mpr isFinal⟩
        exact hx.choose
      · have hr : StateTransition.Reaches (pause U) x (U.step x) :=
          Relation.ReflTransGen.single (pause_some _ _ isFinal)
        rw [StateTransition.reaches_eval hr]
        rw [Function.iterate_succ_apply] at he
        apply ih (U.step x) _ he
        cases n with
        | zero => exact (isFinal he).elim
        | succ n => omega

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- A list input with Mathlib's two-sided blank padding. -/
def work (l : List Γ) : ℤ → Γ := (Tape.mk₁ l).nth

theorem work_finite (l : List Γ) (q : Q) (k : ℤ) :
    (Config.mk (work l) q k).finiteTape default := by
  refine ⟨l.length, ?_⟩
  intro i hi
  change (Tape.mk₁ l).nth i = default
  cases i with
  | ofNat n =>
    change l.length < n at hi
    have h : l.length ≤ n := hi.le
    change (Tape.mk' (ListBlank.mk []) (ListBlank.mk l)).nth (n : ℤ) = default
    rw [Tape.mk'_nth_nat, ListBlank.nth_mk, List.getI_eq_getElem?_getD,
      List.getElem?_eq_none h]
    rfl
  | negSucc n =>
    change (ListBlank.mk ([] : List Γ)).nth n = default
    rw [ListBlank.nth_mk, List.getI_eq_getElem?_getD]
    simp

variable {S : Finset Λ} (M : TM0.Machine Γ Λ)

/-- Read the default label on the source copy. -/
def label (q : Option ↥S) : Λ := (q.map Subtype.val).getD default

/-- On the finite support the retraction is the identity on labels. -/
noncomputable def retract (init : default ∈ S) (q : Λ) : ↥S := by
  classical
  exact if h : q ∈ S then ⟨q, h⟩ else ⟨default, init⟩

theorem label_retract (init : default ∈ S) (q : Λ) (hq : q ∈ S) :
    label (some (retract init q)) = q := by
  classical
  simp [label, retract, hq]

def symbol (a : Γ) : TM0.Stmt Γ → Γ
  | .move _ => a
  | .write b => b

def offset : TM0.Stmt Γ → ℤ
  | .move .left => -1
  | .move .right => 1
  | .write _ => 0

omit [Inhabited Γ] in
theorem offset_bound (s : TM0.Stmt Γ) : |offset s| ≤ 1 := by
  cases s with
  | write _ => simp [offset]
  | move d => cases d <;> simp [offset]

noncomputable def absolute (init : default ∈ S) : RawTable (Option ↥S) Γ where
  pair p := match M (label p.1) p.2 with
    | none => (none, p.2)
    | some (q, s) => (some (retract init q), symbol p.2 s)
  delta p := match M (label p.1) p.2 with
    | none => 0
    | some (_, s) => offset s
  unitMove := by
    intro p
    split
    · simp
    · exact offset_bound _

/-- Agreement of the moving-frame and absolute tapes, with support. -/
def aligned (x : TM0.Cfg Γ Λ) (y : Config (Option ↥S) Γ) : Prop :=
  label y.state = x.q ∧ x.q ∈ S ∧ ∀ i, y.tape i = x.Tape.nth (i - y.head)

theorem aligned_read {x : TM0.Cfg Γ Λ} {y : Config (Option ↥S) Γ}
    (h : aligned x y) : y.tape y.head = x.Tape.head := by
  rw [h.2.2, sub_self, Tape.nth_zero]

theorem initial_aligned (s : default ∈ S) (l : List Γ) :
    aligned (TM0.init l : TM0.Cfg Γ Λ)
      (Config.mk (work l) (none : Option ↥S) 0) :=
  ⟨rfl, s, fun i => by simp [work, TM0.init]⟩

def edit (t : Tape Γ) : TM0.Stmt Γ → Tape Γ
  | .move d => t.move d
  | .write b => t.write b

theorem edit_nth (t : Tape Γ) (w : ℤ → Γ) (k : ℤ)
    (hw : ∀ i, w i = t.nth (i - k)) (s : TM0.Stmt Γ) (j : ℤ) :
    write w k (symbol (w k) s) j = (edit t s).nth (j - (k + offset s)) := by
  cases s with
  | write b =>
    simp only [symbol, offset, edit, write, add_zero, Tape.write_nth, sub_eq_zero, hw]
  | move d =>
    cases d with
    | left =>
      simp only [symbol, edit, offset, write_same, Tape.move_left_nth]
      rw [hw, show j - (k + -1) - 1 = j - k by omega]
    | right =>
      simp only [symbol, edit, offset, write_same, Tape.move_right_nth]
      rw [hw, show j - (k + 1) + 1 = j - k by omega]

theorem aligned_respects (ss : TM0.Supports M (↑S : Set Λ)) :
    StateTransition.Respects (TM0.step M) (pause (absolute M (S := S) ss.1)) aligned := by
  rintro ⟨q, t⟩ ⟨w, r, k⟩ h
  have hr : label r = q := h.1
  have hread : w k = t.head := aligned_read h
  cases e : M q t.head with
  | none =>
    simp only [TM0.step, e, Option.map_none]
    rw [pause_none]
    simp [RawTable.step, absolute, hr, hread, e]
  | some p =>
    obtain ⟨q', s⟩ := p
    have hq' : q' ∈ S := ss.2 e h.2.1
    let y : Config (Option ↥S) Γ :=
      ⟨write w k (symbol (w k) s), some (retract ss.1 q'), k + offset s⟩
    have heq : (absolute M (S := S) ss.1).step ⟨w, r, k⟩ = y := by
      simp [RawTable.step, absolute, y, hr, hread, e]
    have hy : aligned (TM0.Cfg.mk q' (edit t s)) y :=
      ⟨label_retract ss.1 _ hq', hq', edit_nth t w k h.2.2 s⟩
    have hp : pause (absolute M (S := S) ss.1) ⟨w, r, k⟩ = some y := by
      unfold pause
      rw [heq]
    have hx : TM0.step M ⟨q, t⟩ = some ⟨q', edit t s⟩ := by
      cases s <;> simp [TM0.step, e, edit]
    rw [hx]
    exact ⟨y, hy, Relation.TransGen.single hp⟩

/-- Exact halting equivalence, uniform in the finite input word. -/
theorem absolute_halts (ss : TM0.Supports M (↑S : Set Λ)) (l : List Γ) :
    (TM0.eval M l).Dom ↔ ∃ n : ℕ, 0 < n ∧
      ((absolute M (S := S) ss.1).step^[n] ⟨work l, none, 0⟩).state = none :=
  (StateTransition.tr_eval_dom (aligned_respects M ss)
    (initial_aligned (S := S) ss.1 l)).symm.trans (pause_dom _ _)

end Billiards.Restart.Post
