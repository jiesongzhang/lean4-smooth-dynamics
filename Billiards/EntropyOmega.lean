module

public import Billiards.EntropyDiscrete
public import Billiards.RestartEscape

/-!
# Collision accumulation on the vertical period-two orbit

Unbounded heads force long returns arbitrarily late in the computation.
In each sufficiently long return, there are interior cap indices of both
parities. The fixed-point tail estimate controls the full outgoing phase.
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tip (e : Axis E) (ρ : ℝ) : E × E := ((1+ρ) • e.vec, -e.vec)

def verticalPair (e : Axis E) (ρ : ℝ) : Set (E × E) :=
  {p | p = tip e ρ ∨ p = tip e.opp ρ}

theorem tip_one (e : Axis E) (ρ : ℝ) : pole e ρ 1 = tip e ρ := by
  simp [pole, tip]

theorem tip_zero (e : Axis E) (ρ : ℝ) : pole e ρ 0 = tip e.opp ρ := by
  norm_num [pole, tip, Axis.alt]

namespace BeamChain

variable [CompleteSpace E] {Q A : Type} {T : Table Q A} {δ : ℝ} {blank : A}
  {f : Frame E} (S : BeamChain T δ blank f) {O : Oval E}

theorem late_pole [Finite Q] [Finite A] (H : Installed S.sides O) (routing : S.Routing)
    (c : Config Q A) (escape : ¬ ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c)
    {j : ℕ} (hj : j < 2) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧
      dist (O.collision^[m] (S.launch c)) (pole f.vertical S.sides.radius j) < ε := by
  obtain ⟨k, hk⟩ := (tail_tendsto.eventually (gt_mem_nhds hε)).exists
  let i := 2 * (k+2) + j
  obtain ⟨n, hn, he⟩ := T.unbounded_late c escape (i + (k+2)) N
  let d := T.step^[n] c
  have size : i + (k+2) < S.length d := he.trans_le
    ((Nat.le_succ _).trans ((abs_succ_le_weight d.head).trans (S.length_bound d).1))
  have hi : i < S.length d := by omega
  rw [(S.length_formula d).1] at size
  have close : dist (S.ray d i) (pole f.vertical S.sides.radius (i % 2)) ≤ tail k :=
    phase_middle (S.port d).A (S.port d).B S.sides.small
      ((S.port d).solved S.sides.small (S.d d)) (-f.H) i k (by unfold i; omega) size
  have trace := (routing.mirrors H).traces
  obtain ⟨m, hm, step⟩ := (S.data trace).iterate_step c n
  change O.collision^[m] (S.launch c) = S.ray d 0 at step
  refine ⟨i+m, by omega, ?_⟩
  rw [Function.iterate_add_apply, step, S.follows d trace i hi]
  rw [show i % 2 = j by unfold i; omega] at close
  exact close.trans_lt hk

theorem vertical_accumulation [Finite Q] [Finite A] (H : Installed S.sides O)
    (routing : S.Routing) (c : Config Q A)
    (escape : ¬ ∃ n : ℕ, 0 < n ∧ T.step^[n] c = c) :
    verticalPair f.vertical S.sides.radius ⊆
      omegaLimit atTop (fun n : ℕ => O.collision^[n]) {S.launch c} := by
  rintro _ (rfl | rfl)
  · rw [← tip_one]
    exact omega_singleton_metric.mpr (S.late_pole H routing c escape (by decide))
  · rw [← tip_zero]
    exact omega_singleton_metric.mpr (S.late_pole H routing c escape (by decide))

end BeamChain
end Billiards.Entropy
