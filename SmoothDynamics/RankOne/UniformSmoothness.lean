/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Uniform smoothness near the origins of a family of charts

The common radius is independent of the index and the derivative order.
The bounds may depend on the order and include the values (order zero).
No topology on the index set is required.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι κ E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A family of smooth maps on a common ball with all derivatives uniformly bounded. -/
def UniformlySmooth (f : ι → E → F) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ i, ContDiffOn ℝ ∞ (f i) (ball 0 r)) ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ i, ∀ x ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C

/-- The same radius and bounds work for a reindexed family. -/
theorem UniformlySmooth.reindex {f : ι → E → F} (hf : UniformlySmooth f) (k : κ → ι) :
    UniformlySmooth (fun j ↦ f (k j)) := by
  obtain ⟨r, hr, h, H⟩ := hf
  refine ⟨r, hr, fun j ↦ h (k j), fun n ↦ ?_⟩
  obtain ⟨C, hC, hCn⟩ := H n
  exact ⟨C, hC, fun j ↦ hCn (k j)⟩

end SmoothDynamics.RankOne
