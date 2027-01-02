/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseCharacterSplit

/-!
# The full stable vector space of a hyperbolic model element

Identify the contracting projection with the space of all vectors
whose positive orbit tends to zero. Its projection and inclusion
intertwine the complete lattice action.
-/

@[expose] public section

open Filter Function Multiplicative Topology

namespace SmoothDynamics.RankOne.Coarse

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {T : U ≃L[ℝ] U}

theorem tendsto_of_contraction (h : gelfandRadius T.toContinuousLinearMap < 1) (x : U) :
    Tendsto (fun n : ℕ ↦ T^[n] x) atTop (𝓝 0) := by
  obtain ⟨B, q, _, hq, hq', hdec⟩ := model_decay h Nat.one_pos
  rw [pow_one] at hdec
  have ht : Tendsto (fun n : ℕ ↦ B * q ^ n * ‖x‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul B).mul_const ‖x‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ht
  simpa only [iterate_fixed (map_zero T) n, sub_zero] using hdec n x 0

theorem zero_of_expansion (h : gelfandRadius T.symm.toContinuousLinearMap < 1) {x : U}
    (hx : Tendsto (fun n : ℕ ↦ T^[n] x) atTop (𝓝 0)) : x = 0 := by
  obtain ⟨B, q, _, hq, hq', hdec⟩ := model_decay h Nat.one_pos
  rw [pow_one] at hdec
  have ht : Tendsto (fun n : ℕ ↦ B * q ^ n * ‖T^[n] x‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul B).mul hx.norm
  have hlim : Tendsto (fun _ : ℕ ↦ ‖x‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht
    have hb := hdec n (T^[n] x) 0
    have hi : T.symm^[n] (T^[n] x) = x :=
      ((show LeftInverse T.symm T from T.symm_apply_apply).iterate n) x
    rw [iterate_fixed (map_zero T.symm), sub_zero, sub_zero, hi] at hb
    exact hb
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

variable {k : ℕ} [FiniteDimensional ℝ U]
    {A : Multiplicative (Fin k → ℤ) →* (U ≃L[ℝ] U)} {a : Fin k → ℤ}

/-- The real range of the spectral projection is exactly the stable set
in the full vector space. -/
theorem CentralProjection.mem_range_iff_tendsto {P : Module.End ℝ U}
    (hp : CentralProjection A P)
    (hs : gelfandRadius (hp.restrictAction (ofAdd a)).toContinuousLinearMap < 1)
    (hu : gelfandRadius (hp.compl.restrictAction (ofAdd (-a))).toContinuousLinearMap < 1)
    (x : U) : x ∈ LinearMap.range P ↔
      Tendsto (fun n : ℕ ↦ (A (ofAdd a))^[n] x) atTop (𝓝 0) := by
  constructor
  · intro hx
    let z : LinearMap.range P := ⟨x, hx⟩
    have ht := tendsto_of_contraction hs z
    have hl := ((LinearMap.range P).subtype.continuous_of_finiteDimensional.tendsto 0).comp ht
    rw [map_zero] at hl
    exact hl.congr fun n ↦ (hp.restrictAction_inclusion (ofAdd a)).iterate_right n z
  · intro hx
    let T := hp.compl.restrictAction (ofAdd a)
    have hc : gelfandRadius T.symm.toContinuousLinearMap < 1 := by
      rw [ofAdd_neg, map_inv] at hu
      exact hu
    let Q : Module.End ℝ U := 1 - P
    have hzero : Q.rangeRestrict x = 0 := by
      apply zero_of_expansion (T := T) hc
      have hl := (Q.rangeRestrict.continuous_of_finiteDimensional.tendsto 0).comp hx
      rw [map_zero] at hl
      exact hl.congr fun n ↦ (hp.compl.restrictAction_projection (ofAdd a)).iterate_right n x
    have hh : x - P x = 0 := congrArg Subtype.val hzero
    exact ⟨x, (sub_eq_zero.mp hh).symm⟩

/-- Contracting part of a full hyperbolic representation, including the
equivariant quotient and the characterization needed for stable leaves. -/
theorem exists_stable_summand (ha : ModelHyperbolic (realAction A (ofAdd a))) :
    ∃ (V : Submodule ℝ U) (C : Multiplicative (Fin k → ℤ) →* (V ≃L[ℝ] V))
      (q : U →ₗ[ℝ] V), Surjective q ∧ (∀ m, Semiconj q (realAction A m) (C m)) ∧
      (∀ m, Semiconj V.subtype (C m) (A m)) ∧
      gelfandRadius (C (ofAdd a)).toContinuousLinearMap < 1 ∧
      ∀ x, x ∈ V ↔ Tendsto (fun n : ℕ ↦ (A (ofAdd a))^[n] x) atTop (𝓝 0) := by
  obtain ⟨P, hp, hs, hu⟩ := exists_stable_projection ha
  exact ⟨LinearMap.range P, hp.restrictAction, P.rangeRestrict, P.surjective_rangeRestrict,
    hp.restrictAction_projection, hp.restrictAction_inclusion, hs, hp.mem_range_iff_tendsto hs hu⟩

end SmoothDynamics.RankOne.Coarse
