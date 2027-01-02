module

public import Mathlib

/-!
# Time between consecutive crossings

These lemmas use a genuine positive first return to a section. They do not
assume that an orbit meeting the section has already completed a whole
number of computation steps. In particular a crossing in the reverse
direction cannot be silently skipped.
-/

@[expose] public section
noncomputable section
namespace Billiards

structure ReturnClock {C X : Type*} (T : C → C) (φ : ℝ → X → X) (ι : C → X) where
  sectionSet : Set X
  time : C → ℝ
  bound : ℝ
  positive : 0 < bound
  lower : ∀ c, bound ≤ time c
  starts : ∀ c, ι c ∈ sectionSet
  zero : ∀ c, φ 0 (ι c) = ι c
  step : ∀ c t, 0 ≤ t → φ (time c + t) (ι c) = φ t (ι (T c))
  first : ∀ c t, 0 < t → t < time c → φ t (ι c) ∉ sectionSet

namespace ReturnClock
variable {C X : Type*} {T : C → C} {φ : ℝ → X → X} {ι : C → X}
variable (R : ReturnClock T φ ι)

def elapsed (c : C) : ℕ → ℝ
  | 0 => 0
  | n+1 => R.time c + elapsed (T c) n

theorem time_pos (c : C) : 0 < R.time c := R.positive.trans_le (R.lower c)

theorem elapsed_ge (c : C) (n : ℕ) : n * R.bound ≤ R.elapsed c n := by
  induction n generalizing c with
  | zero => simp [elapsed]
  | succ n ih =>
    rw [elapsed, Nat.cast_succ,add_mul,one_mul]
    linarith [ih (T c),R.lower c]

theorem elapsed_nonneg (c : C) (n : ℕ) : 0 ≤ R.elapsed c n :=
  (mul_nonneg (Nat.cast_nonneg _) R.positive.le).trans (R.elapsed_ge c n)

theorem elapsed_pos (c : C) {n : ℕ} (hn : 0 < n) : 0 < R.elapsed c n :=
  (mul_pos (Nat.cast_pos.mpr hn) R.positive).trans_le (R.elapsed_ge c n)

theorem shift (c : C) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    φ (R.elapsed c n + t) (ι c) = φ t (ι (T^[n] c)) := by
  induction n generalizing c with
  | zero => simp [elapsed]
  | succ n ih =>
    rw [elapsed,add_assoc,R.step c _ (add_nonneg (R.elapsed_nonneg _ _) ht),
      ih (T c), Function.iterate_succ_apply]

theorem crossing (c : C) (n : ℕ) : φ (R.elapsed c n) (ι c) = ι (T^[n] c) := by
  simpa only [add_zero,R.zero] using R.shift c n 0 le_rfl

theorem split (c : C) (t : ℝ) (ht : 0 ≤ t) :
    ∃ n : ℕ, ∃ s : ℝ, 0 ≤ s ∧ s < R.time (T^[n] c) ∧ t = R.elapsed c n + s := by
  obtain ⟨N,hN⟩ := exists_nat_gt (t / R.bound)
  have hn := (div_lt_iff₀ R.positive).mp hN
  clear hN
  induction N generalizing c t with
  | zero => simp at hn; exact False.elim ((not_lt_of_ge ht) hn)
  | succ N ih =>
    by_cases h : t < R.time c
    · exact ⟨0,t,ht,h,by simp [elapsed]⟩
    have hb := R.lower c
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    obtain ⟨n,s,h₀,h₁,he⟩ :=
      ih (T c) (t - R.time c) (by linarith) (by linarith)
    refine ⟨n+1,s,h₀,?_,?_⟩
    · rw [Function.iterate_succ_apply]; exact h₁
    · rw [elapsed]; linarith

theorem section_iff (c : C) (t : ℝ) (ht : 0 ≤ t) :
    φ t (ι c) ∈ R.sectionSet ↔ ∃ n, t = R.elapsed c n := by
  constructor
  · intro h
    obtain ⟨n,s,h₀,h₁,he⟩ := R.split c t ht
    rw [he,R.shift _ _ _ h₀] at h
    have hs : s = 0 := le_antisymm (le_of_not_gt (fun hp ↦ R.first _ _ hp h₁ h)) h₀
    exact ⟨n,by rw [he,hs,add_zero]⟩
  · rintro ⟨n,rfl⟩
    rw [R.crossing]
    apply R.starts

include R in
theorem periodic_iff (hi : Function.Injective ι) (c : C) :
    (∃ t : ℝ, 0 < t ∧ φ t (ι c) = ι c) ↔ ∃ n : ℕ, 0 < n ∧ T^[n] c = c := by
  constructor
  · rintro ⟨t,ht,hp⟩
    have hs : φ t (ι c) ∈ R.sectionSet := hp.symm ▸ R.starts c
    obtain ⟨n,rfl⟩ := (R.section_iff c t ht.le).mp hs
    refine ⟨n,?_,hi ((R.crossing c n).symm.trans hp)⟩
    cases n
    · simp [elapsed] at ht
    · omega
  · rintro ⟨n,hn,hp⟩
    exact ⟨R.elapsed c n,R.elapsed_pos c hn,by rw [R.crossing,hp]⟩

/-- A target is read at a crossing. Inside each flight block, visits to it
can only arise from one of the two adjacent labels. -/
theorem target_iff (G : Set X) (mark : C → Prop)
    (at_crossing : ∀ d, mark d → ι d ∈ G)
    (no_other : ∀ d s, 0 ≤ s → s < R.time d → φ s (ι d) ∈ G → mark d ∨ mark (T d))
    (c : C) (hc : ¬ mark c) :
    (∃ t : ℝ, 0 < t ∧ φ t (ι c) ∈ G) ↔ ∃ n : ℕ, mark (T^[n] c) := by
  constructor
  · rintro ⟨t,ht,hg⟩
    obtain ⟨n,s,h₀,h₁,he⟩ := R.split c t ht.le
    rw [he,R.shift c n s h₀] at hg
    rcases no_other _ _ h₀ h₁ hg with h|h
    · exact ⟨n,h⟩
    · exact ⟨n+1,by rw [Function.iterate_succ_apply']; exact h⟩
  · rintro ⟨n,hn⟩
    have hp : 0 < n := Nat.pos_of_ne_zero (fun eq ↦ hc (by simpa [eq] using hn))
    exact ⟨R.elapsed c n,R.elapsed_pos _ hp,by rw [R.crossing]; exact at_crossing _ hn⟩

end ReturnClock
end Billiards
