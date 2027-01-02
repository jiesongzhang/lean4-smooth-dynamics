/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseFrame
import Mathlib.Tactic.Positivity

/-!
# Nonredundant parameters of a single slope

The chart of the retraction sends fixed points z to Pz. This makes
the inverse on that plaque particularly simple. It is the restriction
of the linear row of the chosen coordinates.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {R : ℕ → X → E → E} {i : ℕ} {v : X → E → E}

/-- Parametrization of one slope in the full stable coordinates. Its
inverse on that slope is induced by the bounded linear coordinate row. -/
structure Slice (R : ℕ → X → E → E) (i : ℕ) (v : X → E → E) (J : Type*)
    [NormedAddCommGroup J] [NormedSpace ℝ J] where
  frame : Coordinates (lin v) J
  param : X → J → E
  regular : Leafwise param
  tangent : ∀ x, fderiv ℝ (param x) 0 = frame.column x
  image : ∀ᶠ z in 𝓝 (0 : J), ∀ x, R i x (param x z) = param x z
  inverse : ∀ᶠ z in 𝓝 (0 : E), ∀ x, R i x z = z → param x (frame.row x z) = z

section Construction

variable [MetricSpace X] [FiniteDimensional ℝ E]

theorem Block.slice (V : Block R i v) (C : Coordinates (lin v) J) :
    Nonempty (Slice R i v J) := by
  obtain ⟨e, he, hd, h⟩ := V.germ.straighten V.idempotent
  obtain ⟨_, _, hb⟩ := C.upper
  have hc := Leafwise.linear hb
  have hp := he.leafwise.comp hc
  refine ⟨C, _, hp, fun x ↦ ?_, ?_, ?_⟩
  · have he' : HasFDerivAt (e x) (ContinuousLinearMap.id ℝ E) (C.column x 0) := by
      rw [map_zero, ← hd]
      exact he.derivative x
    exact ((he'.comp 0 (C.column x).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.id_comp _)).fderiv
  · filter_upwards [hc.small h, hp.small V.retract] with z hz hv
    intro x
    have hfix : v x (e x (C.column x z)) = e x (C.column x z) :=
      (hz x x).1.trans (congrArg (e x) (C.fixed x z))
    have him := (hv x x).1
    simp only [comp_apply, hfix] at him
    exact him
  · filter_upwards [h, V.retract] with z hz hv
    intro x hx
    rw [comp_apply, C.project]
    exact (hz x).2.1 ((hv x).2 hx)

/-- On a compact connected base every slope can use its tangent at
one reference point as the parameter space. -/
theorem Block.slice_at [CompactSpace X] [PreconnectedSpace X] (V : Block R i v) (a : X) :
    Nonempty (Slice R i v (Fiber (lin v) a)) := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C⟩ := coordinates V.germ.continuous_linear_part V.linear_projection a
  exact V.slice C

end Construction

namespace Slice

variable (S : Slice R i v J)

def plaque (p : X → E → X) (a : ℝ) : X → J → X :=
  fun x z ↦ p x (S.param x (a • z))

/-- The new coordinate change induced by the map c of full plaques
over σ. -/
def induced (σ : X → X) (c : X → E → E) : X → J → J :=
  fun x ↦ S.frame.row (σ x) ∘ c x ∘ S.param x

theorem regular_induced {c : X → E → E} (σ : X → X) (hc : Leafwise c) :
    Leafwise (S.induced σ c) := by
  obtain ⟨L, _, hb⟩ := S.frame.lower
  have h : Leafwise (fun x ↦ S.frame.row (σ x)) :=
    Leafwise.linear (L := fun x ↦ S.frame.row (σ x)) (B := L) (fun x ↦ hb _)
  exact h.comp (hc.comp S.regular)

theorem first_induced {c : X → E → E} {q L K : ℝ} (σ : X → X)
    (hc : Leafwise c) (hC : ∀ᶠ z in 𝓝 (0 : E), ∀ x, ‖fderiv ℝ (c x) z‖ ≤ q)
    (hL : ∀ᶠ z in 𝓝 (0 : J), ∀ x, ‖fderiv ℝ (S.param x) z‖ ≤ L)
    (hK : ∀ x, ‖S.frame.row x‖ ≤ K) :
    ∀ᶠ z in 𝓝 (0 : J), ∀ x, ‖fderiv ℝ (S.induced σ c x) z‖ ≤ K * (q * L) := by
  have h : Leafwise (fun x ↦ S.frame.row (σ x)) :=
    Leafwise.linear (L := fun x ↦ S.frame.row (σ x)) (B := K) (fun x ↦ hK _)
  refine h.first_comp (hc.comp S.regular) (Eventually.of_forall ?_)
    (hc.first_comp S.regular hC hL)
  intro z x
  rw [(S.frame.row (σ x)).hasFDerivAt.fderiv]
  exact hK _

/-- A map preserving the selected endpoint in the full coordinates
induces the same map in the new parameters on a common neighborhood. -/
theorem transfer {N : ℕ} {σ : X → X} {c : X → E → E}
    (hi : i < N) (hc : Leafwise c) (ht : Transports R N σ c) :
    ∀ᶠ z in 𝓝 (0 : J), ∀ x, S.param (σ x) (S.induced σ c x z) = c x (S.param x z) := by
  filter_upwards [S.image, S.regular.small ht, (hc.comp S.regular).small S.inverse]
    with z hz hs hi'
  intro x
  apply hi' x (σ x)
  rw [comp_apply, ← hs x x i hi, hz x]

end Slice


end SmoothDynamics.RankOne.Coarse
