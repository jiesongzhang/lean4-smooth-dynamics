/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseGerm
import Mathlib.Tactic.Positivity

/-!
# Strengthening a single contraction along a family of plaques

Iteration is over the moving center. All identities hold on common
neighborhoods. The radius may shrink under each fixed iterate.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℕ → X → E → E} {N : ℕ} {b c k : X → E → E} {σ : X → X} {q : ℝ}

theorem Germ.rebase (hc : Germ c) (hσ : Continuous σ) : Germ (fun x ↦ c (σ x)) := by
  obtain ⟨A, hA⟩ := hc.regular
  refine ⟨fun x ↦ hc.zero _, A, ?_⟩
  filter_upwards [hA] with z hz
  intro x
  exact ⟨(hz (σ x)).1.comp (g := uncurry c) (f := fun p : X × E ↦ (σ p.1, p.2))
    ((hσ.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd), (hz (σ x)).2⟩

theorem Germ.first_comp {L : ℝ} (hc : Germ c) (hk : Germ k)
    (hC : ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (c x) z‖ ≤ q)
    (hK : ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (k x) z‖ ≤ L) :
    ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (c x ∘ k x) z‖ ≤ q * L :=
  hc.leafwise.first_comp hk.leafwise hC hK

/-- The chart for an iterate, expressed in the chart at its last center. -/
def along (σ : X → X) (c : X → E → E) : ℕ → X → E → E
  | 0 => fun _ ↦ id
  | n + 1 => fun x ↦ c (σ^[n] x) ∘ along σ c n x

/-- Coordinate identities induced by preservation of the model endpoint
projections. Only a common neighborhood of the origin is used. -/
def Transports (R : ℕ → X → E → E) (N : ℕ) (σ : X → X) (c : X → E → E) : Prop :=
  ∀ᶠ z in 𝓝 (0 : E), ∀ x i, i < N → c x (R i x z) = R i (σ x) (c x z)

/-- Source estimates and the naturality of the endpoint projections. -/
structure Step (R : ℕ → X → E → E) (N : ℕ) (σ : X → X) (c : X → E → E) (q : ℝ) : Prop where
  base : Continuous σ
  germ : Germ c
  pos : 0 < q
  first : ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (c x) z‖ ≤ q
  transport : Transports R N σ c

theorem Step.power (S : Step R N σ c q) (n : ℕ) :
    Step R N (σ^[n]) (along σ c n) (q ^ n) := by
  induction n with
  | zero =>
    refine ⟨continuous_id, Germ.identity, pow_pos S.pos _, Eventually.of_forall ?_,
      Eventually.of_forall fun _ _ _ _ ↦ rfl⟩
    intro z x
    rw [along, fderiv_id, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    have hcn := S.germ.rebase ih.base
    have hder : ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (c (σ^[n] x)) z‖ ≤ q :=
      S.first.mono fun _ hz x ↦ hz _
    refine ⟨S.base.iterate _, hcn.comp ih.germ, pow_pos S.pos _, ?_, ?_⟩
    · rw [pow_succ']
      exact hcn.first_comp ih.germ hder ih.first
    · unfold Transports
      filter_upwards [ih.transport, ih.germ.small S.transport] with z hz hs
      intro x i hi
      simp only [along, comp_apply, hz x i hi, hs x _ i hi, iterate_succ_apply']

/-- A smooth left inverse on a common neighborhood. -/
def Inverts (b c : X → E → E) : Prop :=
  ∀ᶠ z in 𝓝 (0 : E), ∀ x, b x (c x z) = z

theorem Step.inverse_power (S : Step R N σ c q) (hb : Germ b) (hbc : Inverts b c) (n : ℕ) :
    ∃ B : X → E → E, Germ B ∧ Inverts B (along σ c n) := by
  induction n with
  | zero => exact ⟨_, Germ.identity, Eventually.of_forall fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨B, hB, hinv⟩ := ih
    refine ⟨_, hB.comp (hb.rebase (S.base.iterate n)), ?_⟩
    unfold Inverts
    filter_upwards [hinv, (S.power n).germ.small hbc] with z hz hi
    intro x
    simp only [along, comp_apply, hi x _, hz x]

omit [MetricSpace X] in
/-- Periodic centers retain the same periods for every power of a shift. -/
theorem periodic_power {d : Set X} {τ : d → d}
    (hp : ∀ x, ∃ p : ℕ, 0 < p ∧ τ^[p] x = x) (n : ℕ) (x : d) :
    ∃ p : ℕ, 0 < p ∧ (τ^[n])^[p] x = x := by
  obtain ⟨p, hp, hx⟩ := hp x
  refine ⟨p, hp, ?_⟩
  rw [← iterate_mul, Nat.mul_comm, iterate_mul]
  exact iterate_fixed hx n


end SmoothDynamics.RankOne.Coarse
