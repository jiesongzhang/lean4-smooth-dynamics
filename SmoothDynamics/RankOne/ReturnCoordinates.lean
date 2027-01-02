/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PlaqueReturn
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Transporting the return to a submersion chart

The inverse chart takes the marked orbit back to the original vertical
motion. Differentiating this identity transfers the quantitative freeness
estimate. This works even when chart choices do not depend continuously
on the plaque center.
-/

@[expose] public section

open Filter Function Metric Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E Y V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace PlaqueReturn

variable {Q : ι → E → Y} {T : ι → E → E} {S : ι → V × E → E} {B : V →L[ℝ] V}
  {c : ι → E → Y × V} {e : ι → Y × V → E}
  (A : PlaqueReturn Q T S B) (C : UniformSubmersionChart Q c e)

include A C

theorem return_pullback :
    UniformNear (fun i z ↦ e i (z.1, returnInChart c e T i z) = T i (e i z)) := by
  have h := C.left.comp ((A.smooth.small A.fixed).comp (C.smoothInv.small C.zeroInv))
  exact ((A.return_eq C).and h).mono fun i _ hx ↦ (congrArg (e i) hx.1.symm).trans hx.2

theorem action_pullback :
    UniformNear (fun i p ↦ e i (p.2.1, actionInChart c e S i p) = S i (p.1, e i p.2)) := by
  have h := C.left.comp ((A.move.small A.zero).comp
    (C.with_parameter.small (fun i ↦ by simp [C.zeroInv])))
  exact ((A.action_eq C).and h).mono fun i _ hx ↦ (congrArg (e i) hx.1.symm).trans hx.2

theorem orbit_pullback (i : ι) :
    ∀ᶠ v in 𝓝 (0 : V), e i (0, fiberOrbit (actionInChart c e S i) v) = S i (v, 0) := by
  have hi : UniformlySmooth (fun _ : ι ↦ fun v : V ↦ (v, (0 : Y × V))) :=
    UniformlySmooth.linear (ContinuousLinearMap.inl ℝ V (Y × V))
  have h := ((A.action_pullback C).comp (hi.small (fun _ ↦ rfl))).at_index i
  simpa only [fiberOrbit, Prod.fst_zero, C.zeroInv] using h

theorem action_zero (i : ι) : actionInChart c e S i 0 = 0 := by
  simp [actionInChart, C.zeroInv, Prod.mk_zero_zero, A.zero, C.zero]

/-- Pull the orbit derivative back to the original chart. -/
theorem orbit_derivative (i : ι) (v : V) :
    fderiv ℝ (S i) 0 (v, 0) =
      fderiv ℝ (e i) 0 (0, fderiv ℝ (fiberOrbit (actionInChart c e S i)) 0 v) := by
  let O := fiberOrbit (actionInChart c e S i)
  have hO : ContDiffAt ℝ ∞ O 0 := ((A.action_smooth C).at_zero i).comp 0
    (f := fun w : V ↦ (w, (0 : Y × V))) (contDiffAt_id.prodMk contDiffAt_const)
  have hO₀ : O 0 = 0 := A.action_zero C i
  have hs := ((A.move.at_zero i).differentiableAt (by simp)).hasFDerivAt.comp (0 : V)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : V) (0 : E))
  have h₁ := (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Y) (O 0)).comp 0
    (hO.differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (e i) (fderiv ℝ (e i) 0) (0, O 0) := by
    rw [hO₀]
    exact ((C.smoothInv.at_zero i).differentiableAt (by simp)).hasFDerivAt
  have hd := (h₂.comp 0 h₁).unique (hs.congr_of_eventuallyEq (A.orbit_pullback C i))
  exact DFunLike.congr_fun hd.symm v

theorem orbit_lower :
    ∃ K : ℝ, 0 < K ∧ ∀ i v,
      ‖v‖ ≤ K * ‖fderiv ℝ (fiberOrbit (actionInChart c e S i)) 0 v‖ := by
  obtain ⟨K, hK, h⟩ := A.lower
  obtain ⟨M, hM, hb⟩ := C.smoothInv.fderiv_zero
  refine ⟨K * M, mul_pos hK hM, fun i v ↦ ?_⟩
  refine (h i v).trans ?_
  rw [A.orbit_derivative C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  refine ((fderiv ℝ (e i) 0).le_of_opNorm_le (hb i) _).trans ?_
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

/-- Straightening the quotient yields exactly the data used by the
uniform fixed-section theorem. -/
theorem in_chart :
    UniformReturn (returnInChart c e T) (actionInChart c e S) B := by
  obtain ⟨K, hK, hl⟩ := A.orbit_lower C
  refine ⟨fun i ↦ ?_, A.return_smooth C, A.action_smooth C, K, hK, hl⟩
  refine ⟨(A.return_smooth C).at_zero i, (A.action_smooth C).at_zero i,
    A.action_zero C i, ?_, ?_, A.nondegenerate⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h := hl i v
    rw [hv, norm_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  · filter_upwards [A.orbit_pullback C i, A.covariance i] with v he hc
    change (c i (T i (e i (0, fiberOrbit (actionInChart c e S i) v)))).2 =
      (c i (S i (B v, e i 0))).2
    rw [he, hc, C.zeroInv]

end PlaqueReturn

end SmoothDynamics.RankOne
