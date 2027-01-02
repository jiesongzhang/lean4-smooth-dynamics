/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.InteriorEstimates

/-!
# Separate smoothness in spanning directions

Specialize the interior estimates to a single system of curves.
The directions can change with the base point and need not be
integrable, continuous dependence being required only of velocities.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.SpanningCurves

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {d : ℕ} (G : SpanningCurves U d)

/-- Spanning plaques imply smoothness on the open chart, also for
finite-dimensional vector-valued functions. -/
theorem contDiffOn {f : E → F} (ho : IsOpen U) (hc : ContinuousOn f U)
    (h : G.Along f) : ContDiffOn ℝ ∞ f U := by
  intro a ha
  have h₁ : G.singleton.Along (fun _ ↦ f) := UniformlySmooth.reindex h Prod.snd
  have h₂ := G.singleton.interior (fun _ ↦ hc) h₁ (ho.mem_nhds ha) (M := ‖f a‖)
    (fun _ ↦ le_rfl)
  have hd : ContDiffAt ℝ ∞ (fun v ↦ f (a + v)) (a - a) := by
    rw [sub_self]
    exact h₂.at_zero ()
  have he := hd.comp (f := fun x ↦ x - a) a (contDiffAt_id.sub contDiffAt_const)
  simpa only [Function.comp_def, add_sub_cancel] using he.contDiffWithinAt (s := U)

end SmoothDynamics.RankOne.SpanningCurves
