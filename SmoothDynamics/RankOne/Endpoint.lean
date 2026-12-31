/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Projection
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Recovering an inverse estimate from endpoint values

The quantitative hypothesis of `exists_jet_projection` concerns the whole
endpoint span. The model gives a separate inverse estimate for each endpoint
value, with a constant that may depend on the point. Here we pass from those
estimates to a uniform bound on the span. We apply uniform boundedness only
after restricting the normalized linear maps to this finite-dimensional space.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SmoothDynamics.RankOne

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Point-dependent bounds pass to finite linear combinations. -/
theorem growth_of_mem_span (A : ℕ → V →ₗ[ℝ] V) (w : ℕ → ℝ) {S : Set V}
    (hS : ∀ x ∈ S, ∃ C : ℝ, ∀ n, ‖A n x‖ ≤ C * w n)
    {v : V} (hv : v ∈ Submodule.span ℝ S) :
    ∃ C : ℝ, ∀ n, ‖A n v‖ ≤ C * w n := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero =>
    refine ⟨0, fun n => ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨D, hD⟩ := hy
    refine ⟨C + D, fun n => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))
  | smul a x _ hx =>
    obtain ⟨C, hC⟩ := hx
    refine ⟨‖a‖ * C, fun n => ?_⟩
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

variable [FiniteDimensional ℝ V]

/-- If the weight is common to all generators, the constant can be made
uniform on the unit ball of their span. -/
theorem uniform_growth_on_span (A : ℕ → V →ₗ[ℝ] V) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n) {S : Set V}
    (hS : ∀ x ∈ S, ∃ C : ℝ, ∀ n, ‖A n x‖ ≤ C * w n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Submodule.span ℝ S, ∀ n, ‖A n v‖ ≤ C * w n * ‖v‖ := by
  let E := Submodule.span ℝ S
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let B : ℕ → E →L[ℝ] V := fun n =>
    (w n)⁻¹ • ((A n).comp E.subtype).toContinuousLinearMap
  have hnorm (n : ℕ) (x : E) : ‖B n x‖ = ‖A n x‖ / w n := by
    change ‖(w n)⁻¹ • A n (x : V)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw n)), div_eq_mul_inv,
      mul_comm]
  have hpoint (x : E) : ∃ C : ℝ, ∀ n, ‖B n x‖ ≤ C := by
    obtain ⟨C, hC⟩ := growth_of_mem_span A w hS x.property
    refine ⟨C, fun n => ?_⟩
    rw [hnorm]
    exact (div_le_iff₀ (hw n)).mpr (hC n)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := B) hpoint
  refine ⟨C, (norm_nonneg _).trans (hC 0), ?_⟩
  intro v hv n
  let x : E := ⟨v, hv⟩
  have hb := ((B n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg x))
  rw [hnorm] at hb
  have ht := (div_le_iff₀ (hw n)).mp hb
  change ‖A n v‖ ≤ C * ‖v‖ * w n at ht
  rwa [mul_right_comm C] at ht

/-- Using forward invariance, the inverse growth estimate can be applied to
the image of every vector in the endpoint span. -/
theorem endpoint_inverse_lower_bound (H : X → V) (π : X → X)
    (T : ℕ → V ≃ₗ[ℝ] V) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hforward : ∀ n x, T n (H (π x)) ∈ endpointSpan H π)
    (hinverse : ∀ x, ∃ C : ℝ, ∀ n, ‖(T n).symm (H (π x))‖ ≤ C * w n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ endpointSpan H π, ∀ n, ‖v‖ ≤ C * w n * ‖T n v‖ := by
  have hmap (n : ℕ) : endpointSpan H π ≤ (endpointSpan H π).comap (T n).toLinearMap := by
    unfold endpointSpan
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact hforward n x
  have hg : ∀ v ∈ Set.range (fun x => H (π x)),
      ∃ C : ℝ, ∀ n, ‖(T n).symm v‖ ≤ C * w n := by
    rintro _ ⟨x, rfl⟩
    exact hinverse x
  obtain ⟨C, hC, hb⟩ :=
    uniform_growth_on_span (fun n => (T n).symm.toLinearMap) w hw hg
  refine ⟨C, hC, fun v hv n => ?_⟩
  have hmem : T n v ∈ endpointSpan H π := hmap n hv
  have h := hb _ hmem n
  change ‖(T n).symm (T n v)‖ ≤ C * w n * ‖T n v‖ at h
  rwa [(T n).symm_apply_apply] at h

/-- The endpoint projection obtained from estimates only on generating
vectors. The constants in the inverse estimates can vary with `x`. -/
theorem exists_jet_projection_of_generators (H : X → V) (π : X → X)
    (T : ℕ → V ≃ₗ[ℝ] V) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hforward : ∀ n x, T n (H (π x)) ∈ endpointSpan H π)
    (hinverse : ∀ x, ∃ C : ℝ, ∀ n, ‖(T n).symm (H (π x))‖ ≤ C * w n)
    (hdecay : ∀ x, Tendsto (fun n => w n * ‖T n (H x - H (π x))‖) atTop (𝓝 0)) :
    ∃ P : V →ₗ[ℝ] V, IsIdempotentElem P ∧ LinearMap.range P = endpointSpan H π ∧
      errorSpan H π ≤ LinearMap.ker P ∧ (∀ v ∈ endpointSpan H π, P v = v) ∧
      ∀ x, P (H x) = H (π x) := by
  obtain ⟨C, hC, hlower⟩ := endpoint_inverse_lower_bound H π T w hw hforward hinverse
  refine exists_jet_projection H π (fun n => (T n).toLinearMap) (fun n => C * w n)
    (fun n => mul_nonneg hC (hw n).le) hlower ?_
  intro x
  have hd : Tendsto (fun n => C * (w n * ‖T n (H x - H (π x))‖)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hdecay x).const_mul C
  exact hd.congr' (Eventually.of_forall fun n => (mul_assoc C (w n) _).symm)

end SmoothDynamics.RankOne
