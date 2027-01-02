module

public import Billiards.EntropyReflection

/-! # Four boundary portions determine every coded collision

We impose point and normal identities on the two sides and on the two
caps, and require the final chord to the next block to be horizontal.
There is no dynamical hypothesis on the billiard map.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy.BeamChain

open Billiards.Optics Billiards.Restart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Q A : Type} {blank : A} {δ : ℝ} {T : Table Q A} {f : Frame E}
  (S : BeamChain T δ blank f) (O : Oval E)

def cap (c : Config Q A) (i : ℕ) := f.vertical.impact S.sides.radius (S.normal c) i

def u (c : Config Q A) := (S.port c).u S.sides.small (S.d c)

def w (c : Config Q A) := (S.port c).w S.sides.small (S.d c)

/-- Geometric conditions on the marked points of the oval. -/
structure Mirrors : Prop where
  left : ∀ c, (S.port c).A.pt ∈ frontier O.body ∧
    O.normal (S.port c).A.pt = dir (-f.H - S.u c)
  right : ∀ c, (S.port c).B.pt ∈ frontier O.body ∧
    O.normal (S.port c).B.pt = dir (S.w c + f.H)
  cap : ∀ c i, i ≤ S.d c → S.cap c i ∈ frontier O.body ∧
    O.normal (S.cap c i) = S.normal c i
  horizontal : ∀ c, dir ((S.port (T.step c)).A.pt - (S.port c).B.pt) = -f.H

theorem cap_position (c : Config Q A) (i : ℕ) (hi : i ≤ S.d c) :
    (S.ray c (i+1)).1 = S.cap c i :=
  phase_cap (S.port c).A (S.port c).B (-f.H) i hi

theorem direction (c : Config Q A) (i : ℕ) (hi : i < S.d c + 2) :
    (S.ray c i).2 = dir ((S.ray c (i+1)).1 - (S.ray c i).1) :=
  phase_direction (S.port c).A (S.port c).B (-f.H) (S.length_formula c).2 i hi

theorem penultimate (c : Config Q A) : (S.ray c (S.d c+1)).2 = S.w c := by
  rw [S.direction c (S.d c+1) (by omega), S.last, S.cap_position c _ le_rfl,
    w, (S.port c).w_eq S.sides.small (S.d c) (S.length_formula c).2]
  rfl

theorem first_bounce (c : Config Q A) :
    bounce (-f.H) (dir (-f.H - S.u c)) = S.u c :=
  (f.side_reflections ((S.port c).u_forward S.sides.small (S.d c))
    ((S.port c).u_unit S.sides.small (S.d c))).1

theorem last_bounce (c : Config Q A) :
    bounce (S.w c) (dir (S.w c + f.H)) = -f.H :=
  (f.side_reflections ((S.port c).w_forward S.sides.small (S.d c))
    ((S.port c).w_unit S.sides.small (S.d c))).2.1

namespace Mirrors

variable {S O} (H : S.Mirrors O)
include H

theorem side_mem (c : Config Q A) (i : ℕ) (hi : i < S.d c + 3) :
    (S.ray c i).1 ∈ frontier O.body := by
  by_cases h : i = S.d c + 2
  · rw [h, S.last]
    exact (H.right c).1
  cases i with
  | zero =>
    rw [S.first]
    exact (H.left c).1
  | succ j =>
    rw [S.cap_position c j (by omega)]
    exact (H.cap c j (by omega)).1

theorem reflects (c : Config Q A) (i : ℕ) (hi : i < S.d c + 2) :
    bounce (S.ray c i).2 (O.normal (S.ray c (i+1)).1) = (S.ray c (i+1)).2 := by
  by_cases h : i = S.d c + 1
  · rw [h, S.penultimate, S.last]
    change bounce (S.w c) (O.normal (S.port c).B.pt) = -f.H
    rw [(H.right c).2]
    exact S.last_bounce c
  have h' : i ≤ S.d c := by omega
  rw [S.cap_position c i h', (H.cap c i h').2]
  exact phase_bounce (S.port c).A (S.port c).B (-f.H) (S.length_formula c).2
    S.sides.small ((S.port c).solved S.sides.small (S.d c)) i h'

theorem interior (c : Config Q A) (i : ℕ) (hi : i < S.d c + 2) :
    S.ray c i ∈ O.phases ∧ O.collision (S.ray c i) = S.ray c (i+1) := by
  have low : (1:ℝ)/2 ≤ dist (S.ray c i).1 (S.ray c (i+1)).1 :=
    phase_chord_lower (S.port c).A (S.port c).B (-f.H) (S.length_formula c).2
      S.sides.small ((S.port c).solved S.sides.small (S.d c)) i hi
  obtain ⟨hm, he⟩ := O.follow (H.side_mem c i (by omega)) (H.side_mem c (i+1) (by omega))
    low (S.direction c i hi)
  rw [H.reflects c i hi] at he
  exact ⟨hm, he⟩

theorem cross (c : Config Q A) :
    ((S.port c).B.pt, -f.H) ∈ O.phases ∧ O.collision ((S.port c).B.pt, -f.H) =
      ((S.port (T.step c)).A.pt, S.u (T.step c)) := by
  have low := separated_sides f.h_unit (S.port c).nearB (S.port (T.step c)).nearA
  obtain ⟨hm, he⟩ := O.follow (z := ((S.port c).B.pt, -f.H))
    (H.right c).1 (H.left (T.step c)).1 low (H.horizontal c).symm
  dsimp only at he
  rw [(H.left (T.step c)).2, S.first_bounce] at he
  exact ⟨hm, he⟩

theorem traces : S.Traces O.collision :=
  ⟨fun c i hi => (H.interior c i hi).2, fun c => (H.cross c).2⟩

theorem subset_phases : closure (S.data H.traces).coded ⊆ O.phases := by
  apply closure_minimal _ O.compact_phases.isClosed
  rintro z ⟨c, i, hi, rfl⟩
  change i < S.length c at hi
  change O.collision^[i] (S.ray c 0) ∈ O.phases
  rw [S.follows c H.traces i hi]
  rw [(S.length_formula c).1] at hi
  by_cases h : i < S.d c + 2
  · exact (H.interior c i h).1
  · rw [show i = S.d c + 2 by omega, S.last]
    exact (H.cross c).1

theorem continuous : ContinuousOn O.collision (closure (S.data H.traces).coded) :=
  O.collision_cont.mono H.subset_phases

end Mirrors
end Billiards.Entropy.BeamChain
