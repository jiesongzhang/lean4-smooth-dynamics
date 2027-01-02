/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NeutralMarking
public import SmoothDynamics.RankOne.PlaqueReturn
import SmoothDynamics.RankOne.NeutralOrbit
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Freeness in marked group coordinates

Local injectivity of the model exponential passes through the topological
marking. Smoothness of the vertical movement then makes its orbit
differential injective by the one-parameter subgroup argument.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι C D : Type*} {V E : Type}
  [TopologicalSpace ι] [Group C] [TopologicalSpace C] [Group D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace NeutralMarking

variable (P : NeutralMarking ι C E) (M : NeutralModel C D V)

omit [NormedSpace ℝ E] in
theorem free_orbit (i) : ∀ᶠ v in 𝓝 (0 : V), P.moves M i (v, 0) = 0 → v = 0 := by
  filter_upwards [P.read_orbit M i, M.exp_free] with v hv hf
  intro he
  rw [he, P.read_zero] at hv
  exact hf hv.symm

/-- Pointwise differential freeness follows from the marking, including
when the action is smooth only on a small product neighborhood. -/
theorem free_derivative (h : UniformlySmooth (P.moves M)) (i : ι) :
    Injective (fun v ↦ fderiv ℝ (P.moves M i) 0 (v, 0)) := by
  classical
  let O := fun v ↦ P.moves M i (v, 0)
  have h₀ : O 0 = 0 := P.move_zero M i
  have hd := ((h.at_zero i).differentiableAt (by simp)).hasFDerivAt.comp (0 : V)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : V) (0 : E))
  have hO : HasFDerivAt O _ 0 := hd
  suffices h : Injective (fderiv ℝ O 0) by
    rw [hO.fderiv] at h
    exact h
  let L := fun u x ↦ P.moves M i (u, x)
  let T := fun u ↦ if DifferentiableAt ℝ (L u) 0 then L u else fun _ ↦ (0 : E)
  have ht (u) : DifferentiableAt ℝ (T u) (O 0) := by
    rw [h₀]
    unfold T
    split
    · assumption
    · exact differentiableAt_const _
  refine injective_orbit_derivative hO.differentiableAt ?_ T ht ?_
  · rw [h₀]
    exact P.free_orbit M i
  intro v
  have hv : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • v).tendsto 0
    rwa [zero_smul] at ht
  obtain ⟨r, hr, hs, _⟩ := h.bounds
  have hx : Tendsto (fun t : ℝ ↦ (t • v, (0 : E))) (𝓝 0) (𝓝 0) :=
    hv.prodMk_nhds tendsto_const_nhds
  filter_upwards [hx (Metric.ball_mem_nhds _ hr)] with t htv
  have hl : DifferentiableAt ℝ (L (t • v)) 0 :=
    ((hs i (t • v, 0) htv).differentiableAt (by simp)).comp 0
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (t • v) (0 : E)).differentiableAt
  filter_upwards [hv.eventually (P.read_orbit M i)] with s hs
  change P.moves M i ((t + s) • v, 0) = T (t • v) (P.moves M i (s • v, 0))
  rw [P.orbit, M.line, show T (t • v) = L (t • v) from ite_eq_left hl]
  change _ = P.mark i (M.exp (t • v) * P.read i (P.moves M i (s • v, 0)))
  rw [hs]

end NeutralMarking

end SmoothDynamics.RankOne
