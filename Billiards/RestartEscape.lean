module

public import Billiards.Restart

/-!
# Escape of the head

A repeated configuration forces a period beginning at time zero. If the
head remains in a bounded window then its state, head and that finite
subword form an injective record of each distinct orbit point, since the
complementary symbols have never been written. In particular escape holds
also on infinite tapes.
-/

@[expose] public section

namespace Billiards.Restart

variable {Q A : Type}

namespace Config

theorem same {c d : Config Q A} (ht : c.tape = d.tape)
    (hs : c.state = d.state) (hk : c.head = d.head) : c = d := by
  cases c
  cases d
  simp_all

/-- Tape blank off a bounded interval in the absolute cell numbering. -/
def finiteTape (c : Config Q A) (blank : A) : Prop :=
  ∃ N : ℕ, ∀ i : ℤ, N < i.natAbs → c.tape i = blank

end Config

namespace Table

variable (T : Table Q A)

theorem finite_step (c : Config Q A) (blank : A) (h : c.finiteTape blank) :
    (T.step c).finiteTape blank := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + c.head.natAbs, ?_⟩
  intro i hi
  have hne : i ≠ c.head := by
    rintro rfl
    omega
  rw [T.unchanged c i hne]
  exact hN i (by omega)

theorem finite_iterate (c : Config Q A) (blank : A) (h : c.finiteTape blank) (n : ℕ) :
    (T.step^[n] c).finiteTape blank := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact T.finite_step _ blank ih

theorem no_repetition (c : Config Q A)
    (h : ¬ ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c) :
    Function.Injective (fun n : ℕ => T.step^[n] c) := by
  have le (m n : ℕ) (he : T.step^[m] c = T.step^[n] c) : m ≤ n := by
    by_contra hgt
    refine h ⟨m - n, by omega, T.bijective.1.iterate n ?_⟩
    rw [← Function.iterate_add_apply, show n + (m - n) = m by omega]
    exact he
  intro m n e
  exact le_antisymm (le m n e) (le n m e.symm)

/-- Outside an arbitrary set containing the visited cells, the tape is
unchanged. This works for any finite duration. -/
theorem untouched (c : Config Q A) (n : ℕ) (i : ℤ)
    (h : ∀ j : ℕ, j < n → i ≠ (T.step^[j] c).head) :
    (T.step^[n] c).tape i = c.tape i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', T.unchanged _ i (h n (by omega))]
    exact ih (fun j hj => h j (by omega))

theorem unbounded [Finite Q] [Finite A] (c : Config Q A)
    (h : ¬ ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c) (N : ℕ) :
    ∃ n : ℕ, N < (T.step^[n] c).head.natAbs := by
  classical
  by_contra! hb
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have headMem (n : ℕ) : (T.step^[n] c).head ∈ J := by
    have b := hb n
    exact Finset.mem_Icc.mpr (by omega)
  let code : ℕ → Q × ↥J × (↥J → A) := fun n =>
    ((T.step^[n] c).state, ⟨(T.step^[n] c).head, headMem n⟩,
      fun i => (T.step^[n] c).tape i.val)
  have outside (i : ℤ) (hi : i ∉ J) (n : ℕ) : (T.step^[n] c).tape i = c.tape i := by
    refine T.untouched c n i (fun j _ he => ?_)
    exact hi (he.symm ▸ headMem j)
  have inj : Function.Injective code := by
    intro m n e
    apply T.no_repetition c h
    apply Config.same
    · funext i
      by_cases hi : i ∈ J
      · exact congrArg (fun z : Q × ↥J × (↥J → A) => z.2.2 ⟨i, hi⟩) e
      · exact (outside i hi m).trans (outside i hi n).symm
    · exact congrArg Prod.fst e
    · exact congrArg (fun z : Q × ↥J × (↥J → A) => z.2.1.val) e
  exact (Finite.of_injective code inj).false

theorem unbounded_late [Finite Q] [Finite A] (c : Config Q A)
    (h : ¬ ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c) (N k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ N < (T.step^[n] c).head.natAbs := by
  have h' : ¬ ∃ n : ℕ, 0 < n ∧ T.step^[n] (T.step^[k] c) = T.step^[k] c := by
    rintro ⟨n, hn, e⟩
    rw [← Function.iterate_add_apply] at e
    have := T.no_repetition c h (show T.step^[n + k] c = T.step^[k] c from e)
    omega
  obtain ⟨n, hn⟩ := T.unbounded _ h' N
  exact ⟨n + k, by omega, by rwa [Function.iterate_add_apply]⟩

theorem bounded_of_periodic (c : Config Q A)
    (h : ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c) :
    ∃ N : ℕ, ∀ n : ℕ, (T.step^[n] c).head.natAbs ≤ N := by
  obtain ⟨p, hp, e⟩ := h
  let size := fun j : ℕ => (T.step^[j] c).head.natAbs
  refine ⟨(Finset.range p).sup size, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < p
    · exact Finset.le_sup (f := size) (Finset.mem_range.mpr hlt)
    · have hsm := ih (n - p) (by omega)
      rw [show n = (n - p) + p by omega, Function.iterate_add_apply, e]
      exact hsm

theorem escape_iff_nonperiodic [Finite Q] [Finite A] (c : Config Q A) :
    (∀ N k : ℕ, ∃ n : ℕ, k ≤ n ∧ N < (T.step^[n] c).head.natAbs) ↔
      ¬ ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c := by
  constructor
  · intro esc per
    obtain ⟨N, hN⟩ := T.bounded_of_periodic c per
    obtain ⟨n, _, hn⟩ := esc N 0
    exact (not_lt_of_ge (hN n)) hn
  · exact T.unbounded_late c

end Table

end Billiards.Restart
