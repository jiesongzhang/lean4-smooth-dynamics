module

public import Billiards.Restart
public import Billiards.EntropyBudget

/-!
# A finite description of a string of complete returns

We use the actual tape, state and moving head from the reversible
one-tape machine. At length m³ collisions we record the tape in a window
of radius 4m around the initial head, and in a fixed window around zero.
The first window determines the instructions, and the second controls the
accuracy of the impact positions.
-/

@[expose] public section

namespace Billiards.Entropy

open Billiards.Restart

variable {Q A : Type} {X : Type*}

def path (T : Table Q A) (c : Config Q A) (i : ℕ) : ℤ :=
  (T.step^[i] c).head

theorem path_step (T : Table Q A) (c : Config Q A) (i : ℕ) :
    (path T c (i+1) - path T c i).natAbs ≤ 1 := by
  unfold path
  rw [Function.iterate_succ_apply']
  have := abs_le.mp (T.move_bound (T.step^[i] c))
  omega

/-- Agreement on the control registers and a specified set of tape cells. -/
structure Same (P : ℤ → Prop) (c d : Config Q A) : Prop where
  state : c.state = d.state
  head : c.head = d.head
  tape : ∀ k, P k → c.tape k = d.tape k

variable {P : ℤ → Prop} {c d : Config Q A}

theorem Same.restrict {R : ℤ → Prop} (h : Same P c d)
    (sub : ∀ k, R k → P k) : Same R c d :=
  ⟨h.state, h.head, fun k hk => h.tape k (sub k hk)⟩

theorem Same.step (T : Table Q A) (h : Same P c d)
    (read : P c.head) : Same P (T.step c) (T.step d) := by
  rcases c with ⟨t, q, k⟩
  rcases d with ⟨t', q', k'⟩
  rcases h with ⟨hq, hk, ht⟩
  change q = q' at hq
  change k = k' at hk
  subst q'
  subst k'
  change ∀ i, P i → t i = t' i at ht
  have hx := ht k read
  constructor
  · simp [Table.step, hx]
  · simp [Table.step, hx]
  · intro i hi
    simp [Table.step, Restart.write, hx, ht i hi]

/-- Agreement propagates up to and including the final output configuration. -/
theorem Same.throughout {T : Table Q A} (h : Same P c d) {l : ℕ}
    (read : ∀ i < l, P (path T c i)) {i : ℕ} (hi : i ≤ l) :
    Same P (T.step^[i] c) (T.step^[i] d) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ih (by omega)).step T (read i hi)

/-- Concatenation of the first l complete blocks. -/
def complete (T : Table Q A) (B : Config Q A → List X)
    (c : Config Q A) : ℕ → List X
  | 0 => []
  | l+1 => complete T B c l ++ B (T.step^[l] c)

theorem complete_budget {T : Table Q A} {B : Config Q A → List X}
    (cost : ∀ u, weight u.head ≤ (B u).length) (c : Config Q A) (l : ℕ) :
    ∑ i ∈ Finset.range l, weight (path T c i) ≤ (complete T B c l).length := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [complete, List.length_append, Finset.sum_range_succ]
    exact Nat.add_le_add ih (cost _)

abbrev Window (A : Type) (L : ℕ) := Fin (2 * L + 1) → A

def sample (t : ℤ → A) (k : ℤ) (L : ℕ) : Window A L :=
  fun i => t (k + (i.val : ℤ) - L)

theorem sample_eq {t t' : ℤ → A} {k i : ℤ} {L : ℕ}
    (h : sample t k L = sample t' k L) (hi : (i - k).natAbs ≤ L) :
    t i = t' i := by
  let j : Fin (2 * L + 1) := ⟨(i - k + L).toNat, by omega⟩
  have he : k + (j.val : ℤ) - L = i := by dsimp [j]; omega
  have hh := congrFun h j
  simpa only [sample, he] using hh

def clip (M i : ℕ) : Fin (M + 1) := ⟨min M i, by omega⟩

theorem clip_eq {M i j : ℕ} (hi : i ≤ M) (hj : j ≤ M) (h : clip M i = clip M j) :
    i = j := by
  have := congrArg Fin.val h
  simpa only [clip, min_eq_right hi, min_eq_right hj] using this

abbrev BlockRecord (Q A : Type) (m L : ℕ) :=
  Fin (m ^ 3 + 1) × Q × Fin (2 * m ^ 3 + 1) × Window A L × Window A (4 * m)

/-- No head bound is required for an empty string of complete blocks. -/
def blockRecord (m L l : ℕ) (c : Config Q A) : BlockRecord Q A m L :=
  (clip (m ^ 3) l, c.state, clip (2 * m ^ 3) (c.head + ↑(m ^ 3 : ℕ)).toNat,
    sample c.tape 0 L, sample c.tape c.head (4 * m))

/-- Equality of the two windows controls all intermediate tapes. -/
theorem blockRecord_history {T : Table Q A} {l l' m L : ℕ}
    (bc : ∑ i ∈ Finset.range l, weight (path T c i) ≤ m ^ 3)
    (bd : ∑ i ∈ Finset.range l', weight (path T d i) ≤ m ^ 3)
    (h : blockRecord m L l c = blockRecord m L l' d) :
    l = l' ∧ (0 < l → ∀ i ≤ l, Same (fun k => k.natAbs ≤ L)
        (T.step^[i] c) (T.step^[i] d)) := by
  simp only [blockRecord, Prod.mk.injEq] at h
  obtain ⟨hlen, hstate, hhead, hcentral, hlocal⟩ := h
  have he := clip_eq (count_steps bc) (count_steps bd) hlen
  subst l'
  refine ⟨rfl, ?_⟩
  intro hl i hi
  have hc : c.head.natAbs + 1 ≤ m ^ 3 := head_bound bc hl
  have hd : d.head.natAbs + 1 ≤ m ^ 3 := head_bound bd hl
  have hhead' := clip_eq (by omega) (by omega) hhead
  have hk : c.head = d.head := by omega
  rw [← hk] at hlocal
  let R : ℤ → Prop := fun k => k.natAbs ≤ L ∨ (k - c.head).natAbs ≤ 4 * m
  have hs : Same R c d := by
    refine ⟨hstate, hk, ?_⟩
    intro k hR
    rcases hR with ha | ha
    · exact sample_eq hcentral (by simpa using ha)
    · exact sample_eq hlocal ha
  have visits : ∀ j < l, R (path T c j) :=
    fun _ hj => Or.inr (window_bound (path_step T c) bc hj)
  exact (hs.throughout visits hi).restrict (fun _ hx => Or.inl hx)

/-- Concatenation preserves coordinatewise control at a fixed scale. -/
theorem complete_related {T : Table Q A} {B : Config Q A → List X}
    {rel : X → X → Prop} {l : ℕ}
    (h : ∀ i < l, List.Forall₂ rel (B (T.step^[i] c)) (B (T.step^[i] d))) :
    List.Forall₂ rel (complete T B c l) (complete T B d l) := by
  induction l with
  | zero => exact .nil
  | succ l ih =>
    rw [complete, complete]
    exact List.rel_append (ih (fun i hi => h i (by omega))) (h l (by omega))

/-- A local estimate on one block suffices for a whole string at no loss
of resolution. In particular the final output height is also controlled. -/
theorem blockRecord_related {T : Table Q A} {B : Config Q A → List X}
    {rel : X → X → Prop} {l l' m L : ℕ}
    (cost : ∀ u, weight u.head ≤ (B u).length)
    (one : ∀ u v, Same (fun k => k.natAbs ≤ L) u v →
      Same (fun k => k.natAbs ≤ L) (T.step u) (T.step v) →
      List.Forall₂ rel (B u) (B v))
    (bc : (complete T B c l).length ≤ m ^ 3)
    (bd : (complete T B d l').length ≤ m ^ 3)
    (h : blockRecord m L l c = blockRecord m L l' d) :
    List.Forall₂ rel (complete T B c l) (complete T B d l') := by
  obtain ⟨he, hist⟩ := blockRecord_history
    ((complete_budget cost c l).trans bc) ((complete_budget cost d l').trans bd) h
  subst l'
  apply complete_related
  intro i hi
  apply one _ _ (hist (by omega) i hi.le)
  simpa only [Function.iterate_succ_apply'] using hist (by omega) (i + 1) hi

end Billiards.Entropy
