/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Straightening a retraction at its fixed point

Equation (2.6) of JZM:2701.0001v1 is local. Retraction identities in this file
are required only as germs. The coordinate chart identifies both the local
fixed set and the zero fiber. The uniform radius in the paper is a separate
quantitative issue.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The chart in (2.6), with linear part the identity. -/
def retractChart (R : E → E) (P : E →L[ℝ] E) (z : E) : E :=
  P (R z) + ((z - R z) - P (z - R z))

variable {R : E → E} {P : E →L[ℝ] E}

/-- Differentiate a local retraction at a fixed point. -/
theorem derivative_projection (h0 : R 0 = 0) (hR : HasFDerivAt R P 0)
    (hret : ∀ᶠ z in 𝓝 (0 : E), R (R z) = R z) (v : E) : P (P v) = P v := by
  have hR' : HasFDerivAt R P (R 0) := by rw [h0]; exact hR
  have heq : R ∘ R =ᶠ[𝓝 (0 : E)] R := hret
  have hPP : P.comp P = P :=
    (hR'.comp 0 hR).unique (hR.congr_of_eventuallyEq heq)
  exact DFunLike.congr_fun hPP v

/-- The chart intertwines a retraction and a projection at every point where
the retraction identity holds. -/
theorem retractChart_intertwines (hP : ∀ v, P (P v) = P v) {z : E}
    (hz : R (R z) = R z) :
    retractChart R P (R z) = P (retractChart R P z) := by
  simp only [retractChart, hz, sub_self, map_zero, map_add, map_sub, hP, add_zero]

/-- The derivative of the chart is invertible even for an oblique projection. -/
theorem retractChart_derivative (hR : HasFDerivAt R P 0) (hP : ∀ v, P (P v) = P v) :
    HasFDerivAt (retractChart R P) (ContinuousLinearMap.id ℝ E) 0 := by
  have hi : HasFDerivAt id (ContinuousLinearMap.id ℝ E) (0 : E) := hasFDerivAt_id 0
  have hsub := hi.sub hR
  have h := (P.hasFDerivAt.comp 0 hR).add
    (hsub.sub (P.hasFDerivAt.comp 0 hsub))
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub, hP,
    sub_self, sub_zero]
  rw [add_comm, sub_add_cancel]

/-- A genuine local change of coordinates, of the same differentiability class
at the origin as the retraction. Within this chart, the image corresponds to
the fixed space of the derivative and the zero fiber to its kernel. -/
theorem exists_retraction_chart [CompleteSpace E] {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hs : ContDiffAt ℝ n R 0) (h0 : R 0 = 0) (hR : HasFDerivAt R P 0)
    (hret : ∀ᶠ z in 𝓝 (0 : E), R (R z) = R z) :
    ∃ e : OpenPartialHomeomorph E E, 0 ∈ e.source ∧ (e : E → E) = retractChart R P ∧
      e 0 = 0 ∧ ContDiffAt ℝ n e 0 ∧ ContDiffAt ℝ n e.symm 0 ∧
      ∀ᶠ z in 𝓝 (0 : E), e (R z) = P (e z) ∧
        (R z = z ↔ P (e z) = e z) ∧ (R z = 0 ↔ P (e z) = 0) := by
  have hp := derivative_projection h0 hR hret
  have hid : ContDiffAt ℝ n (id : E → E) 0 := contDiffAt_id
  have hu := hid.sub hs
  have hφ : ContDiffAt ℝ n (retractChart R P) 0 :=
    (P.contDiff.contDiffAt.comp 0 hs).add (hu.sub (P.contDiff.contDiffAt.comp 0 hu))
  have hd : HasFDerivAt (retractChart R P) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 :=
    retractChart_derivative hR hp
  let e := hφ.toOpenPartialHomeomorph (retractChart R P) hd hn
  have he : (0 : E) ∈ e.source := hφ.mem_toOpenPartialHomeomorph_source hd hn
  have hz : retractChart R P 0 = 0 := by simp [retractChart, h0]
  have hzero : e 0 = 0 := hz
  refine ⟨e, he, rfl, hzero, hφ, ?_, ?_⟩
  · have hi := hφ.to_localInverse hd hn
    rw [hz] at hi
    exact hi
  have hsource : e.source ∈ 𝓝 (0 : E) := e.open_source.mem_nhds he
  have htarget : ∀ᶠ z in 𝓝 (0 : E), R z ∈ e.source :=
    hR.continuousAt.preimage_mem_nhds (by rw [h0]; exact hsource)
  filter_upwards [hret, hsource, htarget] with z hr hs' ht'
  have hi : e (R z) = P (e z) := retractChart_intertwines hp hr
  refine ⟨hi, ?_, ?_⟩
  · rw [← hi]
    exact ⟨fun h ↦ congrArg e h, fun h ↦ e.injOn ht' hs' h⟩
  · rw [← hi]
    exact ⟨fun h ↦ (congrArg e h).trans hzero,
      fun h ↦ e.injOn ht' he (h.trans hzero.symm)⟩

end SmoothDynamics.RankOne
