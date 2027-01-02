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

end Implements
end Billiards.Restart.History
