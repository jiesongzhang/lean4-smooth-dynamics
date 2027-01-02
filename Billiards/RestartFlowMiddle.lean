module

public import Billiards.RestartFlowVisits
public import Billiards.RestartFlowPole

/-!
# Shadowing a prescribed point of the vertical orbit

Two consecutive impacts near the middle of a long polygon approach
opposite poles. For any fixed time strictly shorter than a diameter
flight, the chord between them is eventually long enough to follow the
corresponding point of the limiting vertical flight.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem advance_bound {p q : E × E} {s a : ℝ} (hs : 0 ≤ s) (hp : dist p q ≤ a) :
    dist (advance p s) (advance q s) ≤ (1+s)*a := by
  rw [Prod.dist_eq, max_le_iff] at hp ⊢
  have ha := dist_nonneg.trans hp.1
  constructor
  · change dist (p.1 + s • p.2) (q.1 + s • q.2) ≤ _
    rw [dist_eq_norm, add_sub_add_comm, ← smul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, ← dist_eq_norm, ← dist_eq_norm]
    linarith [hp.1, mul_le_mul_of_nonneg_left hp.2 hs]
  · change dist p.2 q.2 ≤ _
    linarith [hp.2, mul_nonneg hs ha]

omit [InnerProductSpace ℝ E] in
theorem flight_lower {p q u v : E × E} {a d : ℝ}
    (hp : dist p u ≤ a) (hq : dist q v ≤ a) (h : dist u.1 v.1 = d) :
    d - 2*a ≤ dist p.1 q.1 := by
  rw [Prod.dist_eq, max_le_iff] at hp hq
  have hx := hp.1
  rw [dist_comm] at hx
  linarith [hq.1, dist_triangle u.1 p.1 v.1, dist_triangle p.1 q.1 v.1]

omit [InnerProductSpace ℝ E] in
theorem pole_parity (e : Axis E) (ρ : ℝ) {i j : ℕ} (h : i % 2 = j % 2) :
    pole e ρ (i%2) = pole e ρ j := by
  have he : (((i%2:ℕ):ℤ)-1)%2 = ((j:ℤ)-1)%2 := by omega
  simp only [pole, Axis.alt, he]

end Billiards.Flow

namespace Billiards.Entropy.BeamChain

open Billiards.Flow Billiards.Coding Billiards.Restart Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} {O : Oval E} {Q A : Type} {blank : A} {T : Table Q A}
  (S : BeamChain T δ blank f)

theorem central_ray (c : Config Q A) (k j : ℕ) (hj : j < 2)
    (hl : 4*k + 12 ≤ S.length c) :
    ∃ i < S.d c + 2,
      dist (S.ray c i) (pole f.vertical S.sides.radius j) ≤ tail k ∧
      dist (S.ray c (i+1)) (pole f.vertical S.sides.radius (j+1)) ≤ tail k := by
  let i := 2 * (k+2) + j
  rw [(S.length_formula c).1] at hl
  have estimate (l : ℕ) (a : k+2 ≤ l) (b : l+(k+2) < S.d c + 3) :
      dist (S.ray c l) (pole f.vertical S.sides.radius (l%2)) ≤ tail k :=
    phase_middle (S.port c).A (S.port c).B S.sides.small
      ((S.port c).solved S.sides.small (S.d c)) (-f.H) l k a b
  have e := estimate i (by unfold i; omega) (by unfold i; omega)
  have e' := estimate (i+1) (by unfold i; omega) (by unfold i; omega)
  rw [pole_parity _ _ (j := j) (by unfold i; omega : i % 2 = j % 2)] at e
  rw [pole_parity _ _ (j := j+1) (by unfold i; omega : (i+1) % 2 = (j+1) % 2)] at e'
  exact ⟨i, by unfold i; omega, e, e'⟩

theorem central_visit (H : Installed S.sides O) (R : S.Routing)
    (c : Config Q A) (k j : ℕ) (hj : j < 2)
    (hl : 4*k + 12 ≤ S.length c) (s : ℝ) (hs : 0 ≤ s)
    (ht : s < diameterTime S.sides.radius - 2 * tail k) :
    ∃ t : ℝ, ∃ q : E × E, At O (aim f (S.heightAt c)) t q ∧
      dist q (advance (pole f.vertical S.sides.radius j) s) ≤ (1+s)*tail k := by
  obtain ⟨i, hi, a, b⟩ := S.central_ray c k j hj hl
  have he := flight_lower a b (pole_distance H.positive j)
  have free := (S.chord_impact H R c i hi).clear hs (ht.trans_le he)
  obtain ⟨t, h⟩ := S.reach_ray H R c i hi.le
  exact ⟨t+s, _, h.concat (At.free free), advance_bound hs a⟩

end Billiards.Entropy.BeamChain
