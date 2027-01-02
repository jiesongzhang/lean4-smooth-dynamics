module

public import Billiards.RestartHistory

/-!
# Correctness of a complete history-recording instruction

The ordinary machine is simulated on a two-sided work track. The history
marker stays strictly to the right of the head. A flag remembers the next
work position during both scans. These lemmas apply to every legal
completion of the finite set of local operations.
-/

@[expose] public section

namespace Billiards.Restart.History

variable {Q A : Type}

abbrev Work (A : Type) := ℤ → A
abbrev Hist (Q A : Type) := ℤ → Log Q A

def clean (w : Work A) (h : Hist Q A) (i : ℤ) : Glyph Q A :=
  (w i, h i, false)

def tagged (w : Work A) (h : Hist Q A) (k i : ℤ) : Glyph Q A :=
  (w i, h i, decide (i = k))

theorem write_work (w : Work A) (h : Hist Q A) (k : ℤ) (a : A) :
    write (clean w h) k (a, h k, false) = clean (write w k a) h := by
  funext i
  by_cases he : i = k <;> simp [clean, write, he]

theorem set_flag (w : Work A) (h : Hist Q A) (k : ℤ) :
    write (clean w h) k (w k, h k, true) = tagged w h k := by
  funext i
  by_cases he : i = k <;> simp [clean, tagged, write, he]

theorem clear_flag (w : Work A) (h : Hist Q A) (k : ℤ) :
    write (tagged w h k) k (w k, h k, false) = clean w h := by
  funext i
  by_cases he : i = k <;> simp [clean, tagged, write, he]

theorem write_history (w : Work A) (h : Hist Q A) (k i : ℤ) (l : Log Q A) (hi : i ≠ k) :
    write (tagged w h k) i (w i, l, false) = tagged w (write h i l) k := by
  funext j
  by_cases hj : j = i <;> simp [tagged, write, hj, hi]

def saved (h : Hist Q A) (m : ℤ) (p : Record Q A) : Hist Q A :=
  write h m (some (some p))

def bumped (h : Hist Q A) (m : ℤ) (p : Record Q A) : Hist Q A :=
  write (saved h m p) (m + 1) none

/-- There is a unique end marker and every cell beyond it is blank. -/
structure Good (h : Hist Q A) (m : ℤ) : Prop where
  marker : h m = none
  other : ∀ i, i ≠ m → ∃ z, h i = some z
  fresh : ∀ i, m < i → h i = some none

theorem Good.next {h : Hist Q A} {m : ℤ} (g : Good h m) (p : Record Q A) :
    Good (bumped h m p) (m + 1) := by
  constructor
  · simp [bumped]
  · intro i hi
    by_cases he : i = m
    · exact ⟨some p, by simp [bumped, saved, hi, he]⟩
    · obtain ⟨z, hz⟩ := g.other i he
      exact ⟨z, by simp [bumped, saved, hi, he, hz]⟩
  · intro i hi
    have hi' : i ≠ m + 1 := by omega
    have hi'' : i ≠ m := by omega
    simp [bumped, saved, hi', hi'', g.fresh i (by omega)]

/-- An instruction block has positive length and does not visit the sink
at an intermediate time. The endpoints can be either special state. -/
def Leg (T : Machine Q A) (x y : Point Q A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ T.step^[n] x = y ∧
    ∀ j : ℕ, 0 < j → j < n → (T.step^[j] x).state ≠ none

namespace Leg
variable {T : Machine Q A} {x y z : Point Q A}

theorem one (h : T.step x = y) : Leg T x y :=
  ⟨1, by decide, h, fun _ h₁ h₂ => by omega⟩

theorem join (h : Leg T x y) (hy : y.state ≠ none) (k : Leg T y z) : Leg T x z := by
  obtain ⟨a, ha, ea, ia⟩ := h
  obtain ⟨b, hb, eb, ib⟩ := k
  refine ⟨b + a, by omega, by rwa [Function.iterate_add_apply, ea], ?_⟩
  intro j hj hlt
  rcases lt_trichotomy j a with small | eq | large
  · exact ia j hj small
  · rwa [eq, ea]
  · rw [show j = (j - a) + a by omega, Function.iterate_add_apply, ea]
    exact ib _ (by omega) (by omega)

end Leg

open Control

variable {U : RawTable (Option Q) A} {T : Machine Q A}
variable (I : Implements U T)

namespace Implements

include I

theorem do_op (op : Op Q A) (t : Work (Glyph Q A)) (q : State Q A) (k : ℤ)
    (e : (q, t k) = src op) :
    T.step ⟨t, q, k⟩ =
      ⟨write t k (dst U op).2, (dst U op).1, k + distance U (dst U op).1⟩ := by
  simp only [Table.step, e, I.localRule, I.move]

theorem exec_step (w : Work A) (h : Hist Q A) (q : Option Q) (k : ℤ) :
    T.step ⟨clean w h, core q, k⟩ =
      ⟨clean (write w k (U.pair (q, w k)).2) h, some (flag (q, w k)),
        k + U.delta (q, w k)⟩ := by
  rw [I.do_op (.exec (q, w k) (h k)) (clean w h) (core q) k rfl]
  simp [dst, distance, write_work]

theorem flag_step (w : Work A) (h : Hist Q A) (p : Record Q A) (k : ℤ) :
    T.step ⟨clean w h, some (flag p), k⟩ =
      ⟨tagged w h k, some (seek p), k + 1⟩ := by
  rw [I.do_op (.setFlag p (w k) (h k)) (clean w h) (some (flag p)) k rfl]
  simp [dst, distance, set_flag]

theorem right_step (w : Work A) (h : Hist Q A) (p : Record Q A) (k i : ℤ)
    (hi : i ≠ k) {z : Option (Record Q A)} (hi' : h i = some z) :
    T.step ⟨tagged w h k, some (seek p), i⟩ =
      ⟨tagged w h k, some (seek p), i + 1⟩ := by
  have es : (some (seek p), tagged w h k i) = src (.right p (w i) z) := by
    simp [src, tagged, hi, hi']
  have ed : dst U (.right p (w i) z) = (some (seek p), tagged w h k i) := es.symm
  rw [I.do_op _ _ _ _ es, ed]
  simp [distance]

theorem save_step (w : Work A) (h : Hist Q A) (p : Record Q A) (k m : ℤ)
    (hk : k < m) (hm : h m = none) :
    T.step ⟨tagged w h k, some (seek p), m⟩ =
      ⟨tagged w (saved h m p) k, some (advance (U.pair p).1), m + 1⟩ := by
  have hs : (some (seek p), tagged w h k m) = src (.save p (w m)) := by
    simp [src, tagged, hk.ne', hm]
  rw [I.do_op _ _ _ _ hs]
  simp [dst, distance, saved, write_history _ _ _ _ _ hk.ne']

theorem put_step (w : Work A) (h : Hist Q A) (p : Record Q A) (k m : ℤ)
    (hk : k < m) (g : Good h m) :
    T.step ⟨tagged w (saved h m p) k, some (advance (U.pair p).1), m + 1⟩ =
      ⟨tagged w (bumped h m p) k, some (rewind (U.pair p).1), m⟩ := by
  have hne : m + 1 ≠ k := by omega
  have e : (some (advance (U.pair p).1), tagged w (saved h m p) k (m + 1)) =
      src (.putEnd (U.pair p).1 (w (m + 1))) := by
    simp [src, tagged, hne, saved, g.fresh (m + 1) (by omega)]
  rw [I.do_op _ _ _ _ e]
  simp [dst, distance, bumped, write_history _ _ _ _ _ hne]

theorem left_step (w : Work A) (h : Hist Q A) (r : Option Q) (k i : ℤ)
    (hi : i ≠ k) {z : Option (Record Q A)} (hi' : h i = some z) :
    T.step ⟨tagged w h k, some (rewind r), i⟩ =
      ⟨tagged w h k, some (rewind r), i - 1⟩ := by
  have es : (some (rewind r), tagged w h k i) = src (.left r (w i) z) := by
    simp [src, tagged, hi, hi']
  have ed : dst U (.left r (w i) z) = (some (rewind r), tagged w h k i) := es.symm
  rw [I.do_op _ _ _ _ es, ed]
  simp [distance, sub_eq_add_neg]

theorem finish_step (w : Work A) (h : Hist Q A) (r : Option Q) (k : ℤ) :
    T.step ⟨tagged w h k, some (rewind r), k⟩ = ⟨clean w h, core r, k⟩ := by
  have es : (some (rewind r), tagged w h k k) = src (.finish r (w k) (h k)) := by
    simp [src, tagged]
  rw [I.do_op _ _ _ _ es]
  simp [dst, clear_flag]

end Implements

end Billiards.Restart.History
