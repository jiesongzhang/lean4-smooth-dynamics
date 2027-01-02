/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseMarked

/-!
# A full contracting summand of the original lattice

The chosen iterate need not be primitive.
-/

@[expose] public section

open Multiplicative

namespace SmoothDynamics.RankOne.Coarse

variable {M J : Type*} [MetricSpace M] [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- The original full leaf coordinates with the lattice action. -/
structure Summand (p : M → J → M) (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (k : ℕ) [AddAction (Fin k → ℤ) M] where
  marking : Marking M Z J
  A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)
  a : Fin k → ℤ
  stable : gelfandRadius (A (ofAdd a)).toContinuousLinearMap < 1
  acts : ∀ m, Acts marking p (fun x ↦ m +ᵥ x) (A (ofAdd m))
  contracts : ∀ x, ‖fderiv ℝ (marking.change (fun y ↦ a +ᵥ y) (A (ofAdd a)) x) 0‖ < 1

end SmoothDynamics.RankOne.Coarse
