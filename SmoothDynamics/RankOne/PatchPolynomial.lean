/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Polynomial approximation on local patches

The degree here is tested on arbitrary affine lines. This lets the
interpolating frame vary with the center and scale. We use only scalar
observations, so no choice of coordinates in the range is necessary.
-/

@[expose] public section

open Polynomial
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth function whose restriction to every affine line has
degree at most `N`, with one bound for all lines. -/
structure PatchPolynomial (N : ℕ) (p : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ p
  line : ∀ x v : E, ∃ q : Polynomial ℝ, q.natDegree ≤ N ∧
    ∀ t : ℝ, p (x + t • v) = q.eval t

namespace PatchPolynomial

variable {N : ℕ} {p q : E → ℝ}

theorem sub (hp : PatchPolynomial N p) (hq : PatchPolynomial N q) :
    PatchPolynomial N (p - q) := by
  refine ⟨hp.smooth.sub hq.smooth, fun x v ↦ ?_⟩
  obtain ⟨a, ha, he⟩ := hp.line x v
  obtain ⟨b, hb, hf⟩ := hq.line x v
  exact ⟨a - b, natDegree_sub_le _ _ |>.trans (max_le ha hb),
    fun t ↦ by rw [Pi.sub_apply, he, hf, eval_sub]⟩

theorem constant (N : ℕ) (c : ℝ) : PatchPolynomial N (fun _ : E ↦ c) :=
  ⟨contDiff_const, fun _ _ ↦ ⟨C c, by simp, fun t ↦ (eval_C (x := t)).symm⟩⟩

end PatchPolynomial

end SmoothDynamics.RankOne
