/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Rounding wall directions in a periodic stabilizer

The index of a lattice subgroup annihilates its quotient. Rounding
after dividing by this one integer therefore gives a bounded error
on the whole ray and at the same time fixes the periodic center.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace SmoothDynamics.RankOne.Coarse

/-- Rounding a real coordinate to a multiple of a positive integer. -/
private theorem scaled_floor_bound (r y : ℝ) (hr : 0 < r) :
    |r * (⌊y / r⌋ : ℝ) - y| ≤ r := by
  have h₁ := (le_div_iff₀ hr).mp (Int.floor_le (y / r))
  have h₂ := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (y / r))
  rw [mul_comm r, abs_le]
  constructor <;> linarith

/-- Round every point of a ray inside a prescribed finite-index
subgroup, with a common error bound for all coordinates and times. -/
theorem round_in_subgroup {k : ℕ} (H : AddSubgroup (Fin k → ℤ)) [H.FiniteIndex]
    (v : Fin k → ℝ) :
    ∃ (r : ℝ) (n : ℕ → Fin k → ℤ), 0 ≤ r ∧ (∀ j, n j ∈ H) ∧
      ∀ j, ‖(fun i ↦ (n j i : ℝ)) - (j : ℝ) • v‖ ≤ r := by
  let r := (H.index : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr (AddSubgroup.index_pos (H := H))
  let b := fun (j : ℕ) (i : Fin k) ↦ ⌊(j : ℝ) * v i / r⌋
  refine ⟨r, fun j ↦ H.index • b j, hr.le, fun j ↦ H.nsmul_index_mem (b j), fun j ↦ ?_⟩
  apply (pi_norm_le_iff_of_nonneg hr.le).mpr
  intro i
  simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    smul_eq_mul, Real.norm_eq_abs]
  exact scaled_floor_bound r _ hr

/-- A finite orbit gives a finite-index additive stabilizer. -/
theorem stabilizer_finiteIndex_of_finite_orbit (G : Type*) [AddGroup G]
    {X : Type*} [AddAction G X] (x : X) (h : (AddAction.orbit G x).Finite) :
    (AddAction.stabilizer G x).FiniteIndex := by
  let := h.to_subtype
  let := Finite.of_equiv _ (AddAction.orbitEquivQuotientStabilizer G x)
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- A commuting action carries a periodic point through a finite orbit
whenever the corresponding fixed-iterate set is finite. -/
theorem finite_orbit_of_periodic (G : Type*) [AddGroup G] {X : Type*} [AddAction G X]
    {F : X → X} (hc : ∀ a : G, Function.Commute (fun y : X ↦ a +ᵥ y) F)
    {m : ℕ} (hf : {y | F^[m] y = y}.Finite) {x : X} (hx : F^[m] x = x) :
    (AddAction.orbit G x).Finite := by
  apply hf.subset
  intro y hy
  obtain ⟨a, rfl⟩ := AddAction.mem_orbit_iff.mp hy
  exact ((hc a).iterate_right m x).symm.trans (congrArg (fun z ↦ a +ᵥ z) hx)

/-- Rounding within a stabilizer keeps every term of the sequence at
the same center, which is essential when using its periodic jet. -/
theorem round_in_stabilizer {k : ℕ} {X : Type*} [AddAction (Fin k → ℤ) X]
    (x : X) (h : (AddAction.orbit (Fin k → ℤ) x).Finite) (v : Fin k → ℝ) :
    ∃ (r : ℝ) (n : ℕ → Fin k → ℤ), 0 ≤ r ∧ (∀ j, n j +ᵥ x = x) ∧
      ∀ j, ‖(fun i ↦ (n j i : ℝ)) - (j : ℝ) • v‖ ≤ r := by
  let := stabilizer_finiteIndex_of_finite_orbit (Fin k → ℤ) x h
  exact round_in_subgroup (AddAction.stabilizer (Fin k → ℤ) x) v


end SmoothDynamics.RankOne.Coarse
