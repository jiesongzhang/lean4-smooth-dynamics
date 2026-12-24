module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Affine fiber coordinates for the two-frequency example

The forcing along an orbit can be any sequence of translations. The
spectrum is defined directly by Fréchet derivatives of compositions.
-/

@[expose] public section

open Filter Topology

namespace InvariantGraphs.ExampleVertical

noncomputable section

abbrev V := ℝ × ℝ

/-- One step of the affine skew product in fiber coordinates. -/
def step (a b : ℝ) (p v : V) : V := (a*v.1 + p.1, b*v.2 + p.2)

/-- Fiber map for the first n translations, in orbit order. -/
def iterate (a b : ℝ) (forcing : ℕ → V) : ℕ → V → V
  | 0 => id
  | n+1 => step a b (forcing n) ∘ iterate a b forcing n

/-- All finite forward exponents of nonzero vertical vectors. -/
def rates (a b : ℝ) (forcing : ℕ → V) (x : V) : Set ℝ :=
  {r | ∃ v : V, v ≠ 0 ∧ Tendsto (fun n : ℕ =>
    (n : ℝ)⁻¹ * Real.log ‖fderiv ℝ (iterate a b forcing n) x v‖) atTop (𝓝 r)}

end

end InvariantGraphs.ExampleVertical
