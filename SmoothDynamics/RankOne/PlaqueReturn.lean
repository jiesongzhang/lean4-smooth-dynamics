/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformSubmersion
public import SmoothDynamics.RankOne.UniformReturn
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# A return on a plaque before choosing submersion coordinates

The quotient is any submersion. Both the return and the vertical
movement preserve it. Freeness is tested on the action at the origin,
independently of the coordinates used to straighten the quotient.
-/

@[expose] public section

open Filter Function Metric Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E Y V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ E] in
theorem UniformNear.at_index {P : ι → E → Prop} (h : UniformNear P) (i : ι) :
    ∀ᶠ x in 𝓝 (0 : E), P i x := by
  obtain ⟨r, hr, h⟩ := h
  exact Filter.eventually_of_mem (ball_mem_nhds _ hr) (h i)

/-- Local return and action on each plaque, with a common model for
the induced action on the vertical parameters. -/
structure PlaqueReturn (Q : ι → E → Y) (T : ι → E → E)
    (S : ι → V × E → E) (B : V →L[ℝ] V) : Prop where
  smooth : UniformlySmooth T
  move : UniformlySmooth S
  zero : ∀ i, S i 0 = 0
  return_base : UniformNear (fun i x ↦ Q i (T i x) = Q i x)
  move_base : UniformNear (fun i p ↦ Q i (S i p) = Q i p.2)
  lower : ∃ K : ℝ, 0 < K ∧ ∀ i v, ‖v‖ ≤ K * ‖fderiv ℝ (S i) 0 (v, 0)‖
  covariance : ∀ i, ∀ᶠ v in 𝓝 (0 : V), T i (S i (v, 0)) = S i (B v, 0)
  nondegenerate : ∀ v, B v = v → v = 0

variable {Q : ι → E → Y} {T : ι → E → E} {S : ι → V × E → E} {B : V →L[ℝ] V}

/-- In a compact family, pointwise freeness is enough. -/
theorem PlaqueReturn.of_compact [TopologicalSpace ι] [CompactSpace ι]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (hT : ContinuousPlaqueDerivatives T) (hS : ContinuousPlaqueDerivatives S)
    (hz : ∀ i, S i 0 = 0) (ht : UniformNear (fun i x ↦ Q i (T i x) = Q i x))
    (hs : UniformNear (fun i p ↦ Q i (S i p) = Q i p.2))
    (hf : ∀ i, Injective (fun v ↦ fderiv ℝ (S i) 0 (v, 0)))
    (hc : ∀ i, ∀ᶠ v in 𝓝 (0 : V), T i (S i (v, 0)) = S i (B v, 0))
    (hn : ∀ v, B v = v → v = 0) : PlaqueReturn Q T S B := by
  refine ⟨hT.smooth, hS.smooth, hz, ht, hs, ?_, hc, hn⟩
  exact compact_uniform_lower
    (L := fun i ↦ (fderiv ℝ (S i) 0).comp (ContinuousLinearMap.inl ℝ V E))
    ((hS.differential.comp continuous_fst).clm_apply
      (continuous_snd.prodMk continuous_const)) hf

theorem PlaqueReturn.fixed (h : PlaqueReturn Q T S B) (i : ι) : T i 0 = 0 := by
  have hb := (h.covariance i).self_of_nhds
  rw [map_zero, Prod.mk_zero_zero, h.zero] at hb
  exact hb

/-- The vertical component of the return in a submersion chart. -/
def returnInChart (c : ι → E → Y × V) (e : ι → Y × V → E)
    (T : ι → E → E) (i : ι) (z : Y × V) : V :=
  (c i (T i (e i z))).2

/-- The vertical component of the action in the same coordinates. -/
def actionInChart (c : ι → E → Y × V) (e : ι → Y × V → E)
    (S : ι → V × E → E) (i : ι) (p : V × (Y × V)) : V :=
  (c i (S i (p.1, e i p.2))).2

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {c : ι → E → Y × V} {e : ι → Y × V → E}

/-- Pull back the quotient by the inverse chart. -/
theorem UniformSubmersionChart.base_inv (C : UniformSubmersionChart Q c e) :
    UniformNear (fun i z ↦ Q i (e i z) = z.1) :=
  C.right.mono fun i z h ↦ (C.base i (e i z)).symm.trans (congrArg Prod.fst h)

/-- The parameter is left unchanged when pulling the action back to the chart. -/
theorem UniformSubmersionChart.with_parameter (C : UniformSubmersionChart Q c e) :
    UniformlySmooth (fun i (p : V × (Y × V)) ↦ (p.1, e i p.2)) :=
  (UniformlySmooth.linear (ContinuousLinearMap.fst ℝ V (Y × V))).prodMk
    (C.smoothInv.comp (UniformlySmooth.linear (ContinuousLinearMap.snd ℝ V (Y × V)))
      (fun _ ↦ rfl))

namespace PlaqueReturn

variable (A : PlaqueReturn Q T S B) (C : UniformSubmersionChart Q c e)

include A C

theorem return_smooth : UniformlySmooth (returnInChart c e T) := by
  have hd := A.smooth.comp C.smoothInv C.zeroInv
  have hg := C.smooth.comp hd (fun i ↦ by simp [C.zeroInv, A.fixed])
  exact (UniformlySmooth.linear (ContinuousLinearMap.snd ℝ Y V)).comp hg
    (fun i ↦ by simp [C.zeroInv, A.fixed, C.zero])

theorem action_smooth : UniformlySmooth (actionInChart c e S) := by
  have hd := A.move.comp C.with_parameter (fun i ↦ by simp [C.zeroInv])
  have hg := C.smooth.comp hd (fun i ↦ by simp [C.zeroInv, Prod.mk_zero_zero, A.zero])
  exact (UniformlySmooth.linear (ContinuousLinearMap.snd ℝ Y V)).comp hg
    (fun i ↦ by simp [C.zeroInv, Prod.mk_zero_zero, A.zero, C.zero])

theorem return_eq :
    UniformNear (fun i z ↦ c i (T i (e i z)) = (z.1, returnInChart c e T i z)) := by
  have hx := A.return_base.comp (C.smoothInv.small C.zeroInv)
  exact (hx.and C.base_inv).mono fun i z h ↦ Prod.ext
    ((C.base i _).trans (h.1.trans h.2)) rfl

theorem action_eq :
    UniformNear (fun i p ↦ c i (S i (p.1, e i p.2)) =
      (p.2.1, actionInChart c e S i p)) := by
  have hx := A.move_base.comp (C.with_parameter.small (fun i ↦ by simp [C.zeroInv]))
  have hy := C.base_inv.comp
    ((UniformlySmooth.linear (ContinuousLinearMap.snd ℝ V (Y × V))).small (fun _ ↦ rfl))
  exact (hx.and hy).mono fun i p h ↦ Prod.ext
    ((C.base i _).trans (h.1.trans h.2)) rfl

end PlaqueReturn

end SmoothDynamics.RankOne
