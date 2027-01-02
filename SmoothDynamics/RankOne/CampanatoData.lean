/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PatchPolynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polynomial approximation on moving balls

Both center and scale may change the approximant. The error is
measured on the entire ball, even when its center is near the boundary
of the set of allowed centers. No relation between the degree bound
and the accuracy exponent is imposed.
-/

@[expose] public section

open Metric Set

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform approximation at order `s` by polynomials of degree at most `N`. -/
structure PatchApprox (U : Set E) (s R C : ℝ) (N : ℕ) (f : E → ℝ) (P : E → ℝ → E → ℝ) :
    Prop where
  radius : 0 < R
  nonneg : 0 ≤ C
  polynomial : ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R, PatchPolynomial N (P x r)
  error : ∀ x ∈ U, ∀ r ∈ Ioo (0 : ℝ) R, ∀ y ∈ ball x r, |f y - P x r y| ≤ C * r ^ s

end SmoothDynamics.RankOne
