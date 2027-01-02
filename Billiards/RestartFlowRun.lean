module

public import Billiards.RestartFlowStrip

/-!
# First return along the reflected polygon

A finite sequence of actual impacts is followed by the last horizontal
flight. Before its endpoint the section is missed. A point of the open
strip can lie only on one of the two horizontal legs.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {f : Frame E} {P : ℕ → E} {n : ℕ} {y z δ : ℝ}

omit [InnerProductSpace ℝ E] in
theorem in_leg (P : ℕ → E) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (ht : s < subtotal P n) :
    ∃ i < n, subtotal P i ≤ s ∧ s < subtotal P i + leg P i := by
  induction n with
  | zero => simp at ht; linarith
  | succ n ih =>
    rcases lt_or_ge s (subtotal P n) with h | h
    · obtain ⟨i, hi, hi'⟩ := ih h
      exact ⟨i, by omega, hi'⟩
    · rw [subtotal_succ] at ht
      exact ⟨n, by omega, h, ht⟩

/-- At low heights, any occurrence in the strip is on one of the
horizontal pieces. A positive-time occurrence cannot be on the section. -/
def Sample (f : Frame E) (δ y z t : ℝ) (p : E × E) : Prop :=
  (0 < t → X f p.1 = 1/2 → Y f p.1 ∈ Set.Ioo (-δ) δ → False) ∧
  (X f p.1 ∈ Set.Ioo (7/16) (9/16) → Y f p.1 ∈ Set.Ioo (-δ) δ →
    Y f p.1 = y ∨ Y f p.1 = z)

namespace Polygon

variable (h : Polygon O f n y z P) (hy : f.coord (1/2) y ∈ interior O.body)
  (hz : f.coord (1/2) z ∈ interior O.body)
include h hy

theorem at_vertex {t : ℝ} (i : ℕ) (hi : i ≤ n) (ht : 0 ≤ t) (q : E × E) :
    At O (aim f y) (entryTime f P + subtotal P i + t) q ↔
      At O (vertex f P n i) t q := by
  induction i generalizing t with
  | zero =>
    rw [subtotal_zero, add_zero]
    exact ⟨(h.entry hy).after ht, At.hit (h.entry hy)⟩
  | succ j ih =>
    rw [subtotal_succ, ← add_assoc, add_assoc]
    have hp := (h.chord j hi).pos
    apply (ih (by omega) (add_nonneg hp.le ht)).trans
    exact ⟨(h.chord j hi).after ht, At.hit (h.chord j hi)⟩

include hz

theorem through {t : ℝ} (ht : 0 ≤ t) (q : E × E) :
    At O (aim f y) (duration f P n + t) q ↔ At O (aim f z) t q := by
  rw [duration, add_assoc (entryTime f P + subtotal P n) (exitTime f P n) t]
  apply (h.at_vertex hy n le_rfl (add_nonneg (h.exit hz).nonneg ht) q).trans
  conv_rhs => rw [← h.last]
  exact ⟨(h.exit hz).after ht, (h.exit hz).prepend⟩

theorem returns {t : ℝ} (ht : 0 ≤ t) :
    billiard O f (duration f P n + t) (launch y) = billiard O f t (launch z) := by
  simp only [billiard, embed_launch, motion]
  exact congrArg (project f) (congrArg select (funext fun q => propext (h.through hy hz ht q)))

theorem observe (hδ : δ ≤ 1/64) (hz' : z ∈ Set.Ioo (-δ) δ)
    {t : ℝ} (ht : 0 ≤ t) (hlt : t < duration f P n) :
    ∃ p, At O (aim f y) t p ∧ Sample f δ y z t p := by
  rcases lt_or_ge t (entryTime f P) with before | after
  · refine ⟨_, At.free ((h.entry hy).clear ht before), ?_⟩
    rw [aim, horizontal]
    simp only [Sample, X_coord, Y_coord]
    exact ⟨fun ht' e => by linarith, fun _ _ => Or.inl trivial⟩
  rcases lt_or_ge (t - entryTime f P) (subtotal P n) with middle | last
  · obtain ⟨i, hi, hlo, hhi⟩ := in_leg P n (by linarith) middle
    let s := t - (entryTime f P + subtotal P i)
    have hs : 0 ≤ s := by unfold s; linarith
    have hs' : s < leg P i := by unfold s; linarith
    refine ⟨advance (vertex f P n i) s, ?_, ?_⟩
    · have he := (h.at_vertex hy i hi.le hs _).mpr (At.free ((h.chord i hi).clear hs hs'))
      rwa [show entryTime f P + subtotal P i + s = t by unfold s; ring] at he
    · have no := h.avoids hδ hz' i hi s hs hs'.le
      exact ⟨fun _ ex ey => no (by rw [ex]; constructor <;> norm_num) ey,
        fun ex ey => (no ex ey).elim⟩
  · let s := t - (entryTime f P + subtotal P n)
    have hs : 0 ≤ s := by unfold s; linarith
    have hs' : s < exitTime f P n := by unfold duration at hlt; unfold s; linarith
    have a : Clear O (vertex f P n n) s :=
      ⟨hs, fun u hu hv => (h.exit hz).inside u hu (hv.trans hs'.le)⟩
    refine ⟨advance (vertex f P n n) s, ?_, ?_⟩
    · have he := (h.at_vertex hy n le_rfl hs _).mpr (At.free a)
      rwa [show entryTime f P + subtotal P n + s = t by unfold s; ring] at he
    · obtain ⟨b, _, hb⟩ := h.right
      rw [vertex, outgoing, ite_eq_left rfl, hb, horizontal]
      rw [exitTime, hb, X_coord] at hs'
      simp only [Sample, X_coord, Y_coord]
      exact ⟨fun _ e => by linarith, fun _ _ => Or.inr trivial⟩

end Polygon
end Billiards.Flow
