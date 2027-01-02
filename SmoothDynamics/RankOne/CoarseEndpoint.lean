/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseStep
public import SmoothDynamics.RankOne.CoarseAbsorption
import Mathlib.Tactic.Positivity

/-!
# Smoothing the next endpoint on a previously constructed plaque

The key equation is written in the full stable coordinates. Suppose k
is a smooth retraction onto the as-yet undeleted slopes. The unknown is
v = Rᵢ ∘ k and the source contraction is c ∘ k. No smoothness of Rᵢ off
the remaining plaque is required, even at the periodic centers. A large
power of one fixed step absorbs the derivative cost of k.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℕ → X → E → E} {N i : ℕ} {b c k : X → E → E} {σ : X → X} {q : ℝ} {d : Set X}

/-- A point of the parent plaque at stage i, i.e., all previously
deleted coordinates vanish. -/
def Tail (R : ℕ → X → E → E) (i : ℕ) (x : X) (z : E) : Prop :=
  ∀ j, j < i → R j x z = 0

/-- An ambient parametrization which is the identity on the parent. -/
def Parent (R : ℕ → X → E → E) (i : ℕ) (k : X → E → E) : Prop :=
  ∀ᶠ z in 𝓝 (0 : E), ∀ x, Tail R i x (k x z) ∧ (Tail R i x z → k x z = z)

/-- Topological data of the ordered endpoint projections. Only the
relations obtained by deleting endpoints in the given order are used. -/
structure Endpoints (R : ℕ → X → E → E) (N : ℕ) : Prop where
  holder : ∀ i, i < N → HolderGerm (R i)
  image : ∀ᶠ z in 𝓝 (0 : E), ∀ x i, i < N →
    Tail R i x (R i x z) ∧ R i x (R i x z) = R i x z
  separates : ∀ᶠ z in 𝓝 (0 : E), ∀ x, Tail R N x z → z = 0

/-- At each periodic center a smooth extension on the full stable
space agrees with the endpoint projection on the parent. -/
def Wall (R : ℕ → X → E → E) (i : ℕ) (x : X) : Prop :=
  ∃ f : E → E, ContDiffAt ℝ ∞ f 0 ∧ ∀ᶠ z in 𝓝 (0 : E), Tail R i x z → f z = R i x z

/-- One fixed contracting step, preserving a dense family of periodic
centers. The smooth inverse is only needed near the centers. -/
def Returns (R : ℕ → X → E → E) (N : ℕ) (d : Set X) : Prop :=
  ∃ (σ : X → X) (τ : d → d) (c b : X → E → E) (q : ℝ),
    Semiconj Subtype.val τ σ ∧ (∀ x, ∃ p : ℕ, 0 < p ∧ τ^[p] x = x) ∧
    Step R N σ c q ∧ q < 1 ∧ Germ b ∧ Inverts b c

/-- Pull back a periodic extension to the full coordinate ball using
the parent retraction. -/
theorem Wall.smooth {x : X} (h : Wall R i x) (hk : Germ k) (hr : Parent R i k) :
    ContDiffAt ℝ ∞ (R i x ∘ k x) 0 := by
  obtain ⟨f, hf, he⟩ := h
  have hf' : ContDiffAt ℝ ∞ f (k x 0) := by rw [hk.zero]; exact hf
  apply (hf'.comp 0 (hk.smooth x)).congr_of_eventuallyEq
  filter_upwards [hr, hk.small he] with z hz hz'
  exact (hz' x (hz x).1).symm

theorem Step.parent_equation (S : Step R N σ c q) (hbc : Inverts b c)
    (hi : i < N) (hR : HolderGerm (R i)) (hk : Germ k) (hr : Parent R i k) :
    ∀ᶠ z in 𝓝 (0 : E), ∀ x,
      (R i x ∘ k x) z = b x ((R i (σ x) ∘ k (σ x)) ((c x ∘ k x) z)) := by
  filter_upwards [hr, hk.small S.transport, (S.germ.comp hk).small hr,
    (hR.comp hk).small hbc] with z hz hT hfix hleft
  intro x
  have ht : Tail R i (σ x) (c x (k x z)) := by
    intro j hj
    rw [← hT x x j (hj.trans hi), (hz x).1 j hj, S.germ.zero]
  have hf : k (σ x) (c x (k x z)) = c x (k x z) := (hfix x (σ x)).2 ht
  simp only [comp_apply, hf, ← hT x x i hi]
  exact (hleft x x).symm

/-- A power of the given return gives smoothness of the endpoint
retraction, uniformly on the whole family of parent plaques. -/
theorem Returns.endpoint [FiniteDimensional ℝ E] (S : Returns R N d) (hd : Dense d)
    (hi : i < N) (hR : HolderGerm (R i)) (hk : Germ k) (hr : Parent R i k)
    (hwall : ∀ x : d, Wall R i x.val) :
    Germ (fun x ↦ R i x ∘ k x) := by
  obtain ⟨σ, τ, c, b, q, hστ, hp, hS, hq, hb, hbc⟩ := S
  obtain ⟨L, hL, hbound⟩ := hk.derivative_bound
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hL) hq
  obtain ⟨B, hB, hinv⟩ := hS.inverse_power hb hbc n
  have h := hS.power n
  refine (hR.comp hk).absorb hd (periodic_power hp n) (fun x ↦ (hwall x).smooth hk hr)
    hB (h.germ.comp hk) (mul_pos h.pos hL) ((lt_div_iff₀ hL).mp hn)
    (h.germ.first_comp hk h.first hbound) ?_
  filter_upwards [h.parent_equation hinv hi hR hk hr] with z hz
  intro x
  rw [show (τ^[n] x).val = σ^[n] x.val from hστ.iterate_right n x]
  exact hz x.val


end SmoothDynamics.RankOne.Coarse
