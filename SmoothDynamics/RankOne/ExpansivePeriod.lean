/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Expansivity
public import SmoothDynamics.RankOne.CoarseStabilizer
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Topology.DiscreteSubset

/-!
# Finite orbits for a commuting action

For each period the two-sided expansive test reduces to a finite
list of inequalities. This isolates every point of the closed
fixed set, which is therefore finite by compactness.
-/

@[expose] public section

open Filter Function Set Topology

namespace SmoothDynamics.RankOne

variable {X : Type*} [MetricSpace X] [CompactSpace X] {g : X ≃ₜ X} {ε : ℝ}

omit [CompactSpace X] in
private theorem periodic_close {x : X} {m : ℕ} (hm : 0 < m) (hx : IsPeriodicPt g m x)
    (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, IsPeriodicPt g m y → ∀ n : ℕ, dist (g^[n] x) (g^[n] y) < ε := by
  have hv : ∀ᶠ y in 𝓝 x, ∀ i : Fin m, dist (g^[i.val] x) (g^[i.val] y) < ε := by
    apply eventually_all.mpr
    intro i
    exact (continuous_const.dist (g.continuous.iterate i.val)).continuousAt.eventually
      (gt_mem_nhds (by simpa using he))
  filter_upwards [hv] with y hy hp n
  rw [← hx.iterate_mod_apply n, ← hp.iterate_mod_apply n]
  exact hy ⟨n % m, Nat.mod_lt _ hm⟩

theorem ExpansiveAt.finite_fixed_iterate (h : ExpansiveAt g.toEquiv ε) {m : ℕ} (hm : 0 < m) :
    {x : X | g^[m] x = x}.Finite := by
  have hc : IsCompact {x : X | g^[m] x = x} :=
    (isClosed_eq (g.continuous.iterate m) continuous_id).isCompact
  have hi (x : X) (hx : g^[m] x = x) : IsPeriodicPt g.symm m x := by
    have ht := g.toEquiv.leftInverse_symm.iterate m x
    change g.symm^[m] (g^[m] x) = x at ht
    rwa [hx] at ht
  apply hc.finite
  apply IsDiscrete.of_nhdsWithin
  intro x hx
  apply le_pure_iff.mpr
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (periodic_close (g := g) hm hx h.1),
    mem_nhdsWithin_of_mem_nhds (periodic_close (g := g.symm) hm (hi x hx) h.1)]
    with y hy hy₁ hy₂
  exact (h.2 x y (hy₁ hy) (hy₂ (hi y hy))).symm

/-- The step giving a finite-index stabilizer uses only expansivity
of the distinguished element. -/
theorem ExpansiveAt.finite_orbit (h : ExpansiveAt g.toEquiv ε)
    (G : Type*) [AddGroup G] [AddAction G X]
    (hc : ∀ a : G, Function.Commute (fun x ↦ a +ᵥ x) g) {m : ℕ} (hm : 0 < m) {x : X}
    (hx : g^[m] x = x) : (AddAction.orbit G x).Finite :=
  Coarse.finite_orbit_of_periodic G hc (h.finite_fixed_iterate hm) hx

end SmoothDynamics.RankOne
