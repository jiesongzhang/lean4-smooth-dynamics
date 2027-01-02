module

public import Billiards.EntropyBeams
public import Billiards.EntropyRoof

/-! # Flight times on the closed collision set

The uniform lower bound follows on the caps from the chord estimates
in the fixed-point argument. Between the right and left endpoints it
follows from the separation of the two side neighborhoods. Continuity
of the collision map extends both estimates to limit trajectories.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Billiards.Restart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Axis E} {ρ : ℝ} {d : ℕ} {x : ℤ → E}

section Ray
variable (A : Endpoint e) (B : Endpoint e.opp) (v : E)

theorem phase_cap (i : ℕ) (hi : i ≤ d) :
    (phase A B ρ d x v (i+1)).1 = e.impact ρ x ↑i := by
  rw [phase, ite_eq_right (by omega : i+1 ≠ 0),
    ite_eq_right (by omega : i+1 ≠ d+2), Nat.add_sub_cancel]

theorem phase_chord_lower (hd : d % 2 = 1) (hr : |ρ| ≤ 1/1024)
    (hx : Solves (A.segment B d) ρ x) (i : ℕ) (hi : i < d+2) :
    (1:ℝ)/2 ≤ dist (phase A B ρ d x v i).1 (phase A B ρ d x v (i+1)).1 := by
  cases i with
  | zero =>
    have h := (hx.reflection hr 0).1
    rw [A.prev_link B hd, ite_eq_left rfl] at h
    rw [dist_comm, dist_eq_norm, phase_cap A B v 0 (by omega), phase,
      ite_eq_left rfl, Nat.cast_zero]
    exact h
  | succ j =>
    have h := (hx.reflection hr j).2.1
    rw [A.next_link B hd] at h
    rw [dist_eq_norm, phase_cap A B v j (by omega)]
    by_cases endcap : j = d
    · subst j
      rw [ite_eq_left rfl] at h
      rw [phase, ite_eq_right (by omega : d.succ+1 ≠ 0), ite_eq_left rfl]
      exact h
    · rw [ite_eq_right (by omega : (j : ℤ) ≠ d)] at h
      rw [phase_cap A B v j.succ (by omega), Nat.cast_succ]
      exact h

end Ray

theorem separated_sides {a b H : E} (hu : ‖H‖ = 1) (ha : ‖a-H‖ ≤ (1:ℝ)/64)
    (hb : ‖b - -H‖ ≤ (1:ℝ)/64) : (1:ℝ)/2 ≤ dist a b := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub H a (-H)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub a b (-H)
  have two : ‖H - -H‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ H, norm_smul, Real.norm_eq_abs, hu]
    norm_num
  rw [norm_sub_rev H a] at h₁
  rw [dist_eq_norm]
  linarith

variable {F : E × E → E × E} {K : Set (E × E)}

/-- Unit-speed flight time between two consecutive collisions. -/
def flightTime (F : E × E → E × E) (x : E × E) := dist x.1 (F x).1

omit [InnerProductSpace ℝ E] in
theorem flight_cont (hc : ContinuousOn F K) : ContinuousOn (flightTime F) K := by
  have h : ContinuousOn (fun z : E × E => (F z).1) K := continuous_fst.comp_continuousOn hc
  have h' : ContinuousOn (fun z : E × E => ‖z.1 - (F z).1‖) K :=
    (continuous_fst.continuousOn.sub h).norm
  simpa only [flightTime, dist_eq_norm] using h'

omit [InnerProductSpace ℝ E] in
theorem flight_upper {z : E × E} (hz : ‖z‖ ≤ 2) (hf : ‖F z‖ ≤ 2) :
    flightTime F z ≤ 4 := by
  have hx : ‖z.1‖ ≤ 2 := (le_max_left _ _).trans (by rwa [Prod.norm_def] at hz)
  have hy : ‖(F z).1‖ ≤ 2 := (le_max_left _ _).trans (by rwa [Prod.norm_def] at hf)
  rw [flightTime, dist_eq_norm]
  linarith [norm_sub_le z.1 (F z).1]

namespace BeamChain

variable {Q A : Type} {blank : A} {δ : ℝ} {T : Table Q A}
  {f : Frame E} [CompleteSpace E] (S : BeamChain T δ blank f) (hF : S.Traces F)

theorem norm_le {z : E × E} (hz : z ∈ (S.data hF).coded) : ‖z‖ ≤ 2 := by
  obtain ⟨c, i, hi, rfl⟩ := hz
  let G := S.realization hF
  rw [G.observe c i hi]
  exact phase_bounded (G.left c) (G.right c) G.small (G.fixed c)
    (G.left_bound c) (G.right_bound c) G.speed i

theorem flight_lower {z : E × E} (hz : z ∈ (S.data hF).coded) :
    (1:ℝ)/2 ≤ flightTime F z := by
  obtain ⟨c, i, hi, rfl⟩ := hz
  change i < S.length c at hi
  change (1:ℝ)/2 ≤ flightTime F (F^[i] (S.ray c 0))
  rw [flightTime, S.follows c hF i hi]
  rw [(S.length_formula c).1] at hi
  by_cases h : i < S.d c + 2
  · rw [hF.interior c i h]
    exact phase_chord_lower (S.port c).A (S.port c).B (-f.H) (S.length_formula c).2
      S.sides.small ((S.port c).solved S.sides.small (S.d c)) i h
  · rw [show i = S.d c + 2 by omega, S.last, hF.horizontal]
    exact separated_sides f.h_unit (S.port c).nearB (S.port (T.step c)).nearA

theorem flight_bounds (hc : ContinuousOn F (closure (S.data hF).coded))
    (z : E × E) (hz : z ∈ closure (S.data hF).coded) :
    (1:ℝ)/2 ≤ flightTime F z ∧ flightTime F z ≤ 4 := by
  have low : ∀ x ∈ (S.data hF).coded, (1:ℝ)/2 ≤ flightTime F x :=
    fun _ hx => S.flight_lower hF hx
  have high : ∀ x ∈ (S.data hF).coded, flightTime F x ≤ 4 :=
    fun _ hx => flight_upper (S.norm_le hF hx) (S.norm_le hF ((S.data hF).invariant hx))
  exact ⟨le_on_closure low continuousOn_const (flight_cont hc) hz,
    le_on_closure high (flight_cont hc) continuousOn_const hz⟩

end BeamChain
end Billiards.Entropy
