module

public import Billiards.EntropyDiscrete
public import Billiards.RestartEscape

/-!
# Omega-limit sets in the metric formulation

The closure of every tail gives the usual filter definition in Mathlib.
Closed sets containing even one tail contain the entire omega-limit set.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Billiards.Restart Filter
open scoped Topology InnerProductSpace

theorem omega_singleton_metric {τ X Y : Type*} [LinearOrder τ] [Nonempty τ] [MetricSpace Y]
    {φ : τ → X → Y} {x : X} {y : Y} :
    y ∈ omegaLimit atTop φ {x} ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : τ, ∃ t : τ, N ≤ t ∧ dist (φ t x) y < ε := by
  simp only [omegaLimit_def, Set.mem_iInter]
  constructor
  · intro h ε hε N
    have hm := h (Set.Ici N) (Ici_mem_atTop N)
    obtain ⟨z, ⟨t, ht, w, hw, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hm ε hε
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact ⟨t, ht, by rwa [dist_comm]⟩
  · intro h U hU
    obtain ⟨N, hN⟩ := mem_atTop_sets.mp hU
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht, he⟩ := h ε hε N
    exact ⟨φ t x, ⟨t, hN _ ht, x, rfl, rfl⟩, by rwa [dist_comm]⟩

theorem omega_closed_tail {τ X Y : Type*} [Preorder τ] [TopologicalSpace Y]
    {φ : τ → X → Y} {x : X} {C : Set Y} (hc : IsClosed C) (N : τ)
    (tail : ∀ t : τ, N ≤ t → φ t x ∈ C) : omegaLimit atTop φ {x} ⊆ C := by
  intro y hy
  have h := Set.mem_iInter.mp (Set.mem_iInter.mp hy (Set.Ici N)) (Ici_mem_atTop N)
  refine closure_minimal ?_ hc h
  rintro _ ⟨t, ht, w, hw, rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp hw
  exact tail t ht

theorem omega_singleton_tails {τ X Y : Type*} [LinearOrder τ] [Nonempty τ] [MetricSpace Y]
    {φ : τ → X → Y} {x : X} {y : Y} :
    y ∈ omegaLimit atTop φ {x} ↔ ∀ N, y ∈ closure ((fun t => φ t x) '' Set.Ici N) := by
  rw [omega_singleton_metric]
  constructor
  · intro h N
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht, he⟩ := h ε hε N
    exact ⟨φ t x, ⟨t, ht, rfl⟩, by rwa [dist_comm]⟩
  · intro h ε hε N
    obtain ⟨p, ⟨t, ht, rfl⟩, he⟩ := Metric.mem_closure_iff.mp (h N) ε hε
    exact ⟨t, ht, by rwa [dist_comm]⟩

theorem finite_periodic_range {X : Type*} {F : X → X} {p : X} {k : ℕ}
    (hk : 0 < k) (hp : Function.IsPeriodicPt F k p) :
    (Set.range (fun n : ℕ => F^[n] p)).Finite := by
  apply (Set.finite_range (fun i : Fin k => F^[i.val] p)).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨n%k, Nat.mod_lt _ hk⟩, hp.iterate_mod_apply n⟩

end Billiards.Entropy
