module

public import Billiards.RestartFlowChords
public import Billiards.EntropyCircular
public import Billiards.EntropyPhase

/-!
# The vertical two-bounce orbit

The two circular arcs contain their poles with radial normal. Unit-speed
motion on their common diameter has one impact at each pole per period.
The event convention uses the outgoing velocity there.
-/

@[expose] public section

noncomputable section
namespace Billiards.Flow

open Entropy Optics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {e : Axis E} {ρ : ℝ}

def diameterTime (ρ : ℝ) : ℝ := 2*(1+ρ)

def Vertical (e : Axis E) (ρ : ℝ) : Set (E × E) :=
  {q | ∃ j : ℕ, j < 2 ∧ ∃ s ∈ Set.Ico (0:ℝ) (diameterTime ρ),
    q = advance (pole e ρ j) s}

omit [InnerProductSpace ℝ E] in
theorem pole_next (e : Axis E) (ρ : ℝ) (j : ℕ) :
    pole e ρ (j+1) = (-(pole e ρ j).1, -(pole e ρ j).2) := by
  unfold pole
  rw [show ((↑(j+1) : ℤ)-1) = ((j:ℤ)-1)+1 by omega, Axis.alt_next]
  simp [smul_neg]

omit [InnerProductSpace ℝ E] in
theorem pole_repeat (e : Axis E) (ρ : ℝ) (j : ℕ) :
    pole e ρ (j+1+1) = pole e ρ j := by
  rw [pole_next, pole_next]
  simp

omit [InnerProductSpace ℝ E] in
theorem pole_speed (e : Axis E) (ρ : ℝ) (j : ℕ) : ‖(pole e ρ j).2‖ = 1 := by
  simp only [pole, norm_neg, Axis.unit]

omit [InnerProductSpace ℝ E] in
theorem pole_displacement (e : Axis E) (ρ : ℝ) (j : ℕ) :
    (pole e ρ (j+1)).1 - (pole e ρ j).1 = diameterTime ρ • (pole e ρ j).2 := by
  rw [pole_next]
  simp only [pole, diameterTime, smul_neg, mul_smul, two_smul ℝ]
  abel

omit [InnerProductSpace ℝ E] in
theorem pole_distance (hr : 0 < ρ) (j : ℕ) :
    dist (pole e ρ j).1 (pole e ρ (j+1)).1 = diameterTime ρ := by
  have h : 0 < diameterTime ρ := by unfold diameterTime; positivity
  rw [dist_comm, dist_eq_norm, pole_displacement, norm_smul, pole_speed,
    Real.norm_eq_abs, abs_of_pos h, mul_one]

variable (arcs : O.Circular e ρ) (hr : 0 < ρ)
include arcs hr

theorem pole_normal (j : ℕ) :
    (pole e ρ j).1 ∈ frontier O.body ∧ O.normal (pole e ρ j).1 = -(pole e ρ j).2 := by
  let i := (j:ℤ)-1
  have h : Real.sqrt 3 / 2 < ⟪(e.alt i).vec,(e.alt i).vec⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, (e.alt i).unit]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  change (1+ρ) • (e.alt i).vec ∈ frontier O.body ∧
    O.normal ((1+ρ) • (e.alt i).vec) = - -(e.alt i).vec
  rw [add_smul, one_smul, neg_neg]
  exact ⟨arcs i _ (e.alt i).unit h, arcs.radial hr i (e.alt i).unit h⟩

theorem pole_impact (j : ℕ) :
    Impact O (pole e ρ j) (diameterTime ρ) (pole e ρ (j+1)) := by
  have hp : 0 < diameterTime ρ := by unfold diameterTime; positivity
  have h := (pole_normal arcs hr j).1
  have k := (pole_normal arcs hr (j+1)).1
  have ne : (pole e ρ j).1 ≠ (pole e ρ (j+1)).1 :=
    dist_pos.mp ((pole_distance hr j).symm ▸ hp)
  have ha : (pole e ρ j).1 + diameterTime ρ • (pole e ρ j).2 = (pole e ρ (j+1)).1 := by
    rw [← pole_displacement]
    abel
  refine ⟨hp, inside_chord (O.boundary_inside h) (O.boundary_inside k) ne ha, ha, k, ?_⟩
  rw [(pole_normal arcs hr (j+1)).2, pole_next, bounce]
  simp only [neg_neg, real_inner_self_eq_norm_sq, pole_speed, one_pow, mul_one, two_smul ℝ]
  abel

theorem vertical_periodic {p : E × E} (hp : p ∈ Vertical e ρ) :
    motion O (2*diameterTime ρ) p = p := by
  obtain ⟨j, _, s, hs, rfl⟩ := hp
  have h := pole_impact arcs hr j
  have a := h.clear hs.1 hs.2
  rw [← a.shift (by linarith [h.pos] : 0 ≤ 2*diameterTime ρ),
    show s + 2*diameterTime ρ = diameterTime ρ + (diameterTime ρ+s) by ring,
    h.shift (add_nonneg h.pos.le hs.1), (pole_impact arcs hr (j+1)).shift hs.1,
    pole_repeat, a.value]

end Billiards.Flow
