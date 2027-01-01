/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.QuotientAction
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Group.PowIterate
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Periodic vectors in a linear quotient

The torsion condition can be imposed before passage to a particular
quotient. Descend the surjectivity of each geometric sum to avoid choosing
an invariant complement.
-/

@[expose] public section

open Function

namespace SmoothDynamics.RankOne

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {A : Module.End k V} {B : Module.End k W}
    {P : V →ₗ[k] W}

/-- An intertwiner passes through a finite geometric sum. -/
theorem intertwine_geomSum (h : Semiconj P A B) (n : ℕ) (v : V) :
    P ((∑ i ∈ Finset.range n, A ^ i) v) = (∑ i ∈ Finset.range n, B ^ i) (P v) := by
  have hp (m : ℕ) : P ((A ^ m) v) = (B ^ m) (P v) := by
    rw [pow_apply_eq_iterate A m v, pow_apply_eq_iterate B m (P v)]
    exact h.iterate_right m v
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply,
      LinearMap.add_apply, map_add, ih, hp]

/-- Periodic vectors remain fixed on every finite-dimensional linear
quotient of a representation with this property. -/
theorem fixed_in_factor [CharZero k] [FiniteDimensional k V] [FiniteDimensional k W]
    (h : Semiconj P A B) (hs : Surjective P) {n : ℕ} (hn : 0 < n)
    (hA : ∀ v, (A ^ n) v = v → A v = v) {w : W} (hw : (B ^ n) w = w) :
    B w = w := by
  have surj : Surjective ((∑ i ∈ Finset.range n, B ^ i) : Module.End k W) := by
    intro y
    obtain ⟨v, rfl⟩ := hs y
    obtain ⟨u, hu⟩ := geomSum_surjective_of_fixed (T := A) hn hA v
    exact ⟨P u, (intertwine_geomSum h n u).symm.trans (congrArg P hu)⟩
  have hi : Injective ((∑ i ∈ Finset.range n, B ^ i) : Module.End k W) :=
    LinearMap.injective_iff_surjective.mpr surj
  apply sub_eq_zero.mp
  apply hi
  rw [map_zero]
  change ((∑ i ∈ Finset.range n, B ^ i) * (B - 1)) w = 0
  rw [geom_sum_mul, LinearMap.sub_apply, one_apply_eq_self, hw, sub_self]

/-- The spectral assumption is tested on the complexification of the
original endomorphism, even when the factor is taken over the reals. -/
theorem fixed_in_factor_of_baseChange {F : Type*} [Field F] [Algebra k F]
    [CharZero k] [CharZero F] [IsAlgClosed F]
    [FiniteDimensional k V] [FiniteDimensional k W]
    (h : Semiconj P A B) (hs : Surjective P)
    (hA : NoTorsionEigenvalues (A.baseChange F)) {n : ℕ} (hn : 0 < n)
    {w : W} (hw : (B ^ n) w = w) : B w = w :=
  fixed_in_factor h hs hn (fun _ hv ↦ fixed_of_noTorsion_baseChange hA hn hv) hw

end SmoothDynamics.RankOne
