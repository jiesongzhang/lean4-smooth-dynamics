module

public import Billiards.EntropyOmega
public import Billiards.EntropyImpact
public import Billiards.RestartFlowPole
public import Billiards.RestartFlowLaw

/-!
# Closed flight segments on a periodic trajectory

Velocity jumps at an impact, so a phase orbit in ambient coordinates
need not itself be closed. Add the incoming endpoint velocity of every
flight. A phase on the frontier with strictly inward velocity can belong
to this closed union only as a starting collision.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Billiards.Flow Billiards.Restart Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Oval

variable (O : Oval E) {p q : E × E}

def closedLeg (p : E × E) : Set (E × E) :=
  advance p '' Set.Icc 0 (flightTime O.collision p)

theorem compact_closedLeg (p : E × E) : IsCompact (O.closedLeg p) :=
  isCompact_Icc.image (by unfold advance; fun_prop)

theorem phase_boundary (hp : p ∈ O.phases) : p.1 ∈ frontier O.body := by
  obtain ⟨z, hz, rfl⟩ := hp
  exact hz.1.1

theorem inward_at_start (hp : p ∈ O.phases) (hq : q ∈ O.closedLeg p)
    (edge : q.1 ∈ frontier O.body) (sign : ⟪q.2, O.normal q.1⟫_ℝ < 0) : q = p := by
  obtain ⟨s, hs, rfl⟩ := hq
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, advance_zero]
  have bound := O.support _ edge _ (O.boundary_inside (O.phase_boundary hp))
  change ⟪p.1 - (p.1 + s • p.2), O.normal (p.1 + s • p.2)⟫_ℝ ≤ 0 at bound
  change ⟪p.2, O.normal (p.1 + s • p.2)⟫_ℝ < 0 at sign
  rw [show p.1 - (p.1 + s • p.2) = -(s • p.2) by abel,
    inner_neg_left, real_inner_smul_left] at bound
  exact (not_lt_of_ge (neg_nonpos.mp bound) (mul_neg_of_pos_of_neg h sign)).elim

theorem flight_min (hp : p ∈ O.phases) : (1:ℝ)/2 ≤ flightTime O.collision p := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [flightTime, depart, O.collision_chord hz.1.1 hz.1.2 (O.chord_ne hz)]
  exact hz.2

theorem motion_in_legs {S : Set (E × E)} (sub : S ⊆ O.phases)
    (inv : Set.MapsTo O.collision S S) (hp : p ∈ S) (t : ℝ) (ht : 0 ≤ t) :
    motion O t p ∈ ⋃ q ∈ S, O.closedLeg q := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2*t)
  induction n generalizing p t with
  | zero => push_cast at hn; linarith
  | succ n ih =>
    have leg := O.impact (sub hp)
    rcases lt_or_ge t (flightTime O.collision p) with short | long
    · rw [(leg.clear ht short).value]
      exact Set.mem_iUnion₂.mpr ⟨p, hp, t, ⟨ht, short.le⟩, rfl⟩
    · have h := sub_nonneg.mpr long
      have eq := leg.shift h
      rw [show flightTime O.collision p + (t - flightTime O.collision p) = t by ring] at eq
      rw [eq]
      exact ih (inv hp) _ h (by push_cast at hn; linarith [O.flight_min (sub hp)])

end Oval

variable {e : Axis E} {ρ : ℝ} {O : Oval E}

theorem pole_inward (arcs : O.Circular e ρ) (hr : 0 < ρ) (j : ℕ) :
    ⟪(pole e ρ j).2, O.normal (pole e ρ j).1⟫_ℝ < 0 := by
  rw [(pole_normal arcs hr j).2, inner_neg_right, real_inner_self_eq_norm_sq, pole_speed]
  norm_num

theorem pole_iterate (arcs : O.Circular e ρ) (hr : 0 < ρ) (j n : ℕ) :
    O.collision^[n] (pole e ρ j) = pole e ρ (j+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact (pole_impact arcs hr (j+n)).collision (pole_normal arcs hr (j+n)).1 (pole_speed _ _ _)

theorem pole_outside (f : Frame E) (ρ : ℝ) (j : ℕ) :
    pole f.vertical ρ j ∉ leftSection f := by
  have h : ⟪(f.vertical.alt ((j:ℤ)-1)).vec, f.H⟫_ℝ = 0 := by
    rw [Axis.alt]
    split
    · exact (real_inner_comm _ _).trans f.orth
    · rw [Axis.opp_vec, inner_neg_left]
      change -⟪f.V,f.H⟫_ℝ = 0
      rw [real_inner_comm, f.orth, neg_zero]
  change ¬ ⟪(1+ρ) • (f.vertical.alt ((j:ℤ)-1)).vec,f.H⟫_ℝ < -1/2
  rw [real_inner_smul_left, h]
  linarith

theorem no_periodic_pole {f : Frame E} (arcs : O.Circular f.vertical ρ) (hr : 0 < ρ)
    {x : E × E} (hx : x ∈ leftSection f) {k : ℕ} (hk : 0 < k)
    (period : Function.IsPeriodicPt O.collision k x) (n j : ℕ) :
    O.collision^[n] x ≠ pole f.vertical ρ j := by
  intro eq
  have hn : n ≤ k*n := le_mul_of_one_le_left (Nat.zero_le n) hk
  have p := (period.mul_const n).eq
  have he : O.collision^[k*n-n] (O.collision^[n] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn, p]
  rw [eq, pole_iterate arcs hr] at he
  exact pole_outside f ρ _ (he.symm ▸ hx)

end Billiards.Entropy
