/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseFlag
public import SmoothDynamics.RankOne.LocalFrames
import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Positivity

/-!
# Choosing bounded parameters for a continuous family of projections

An invertible intertwiner at one center extends to nearby centers by
taking its two diagonal blocks relative to the new projection. Thus the
set of projections conjugate to a fixed one is open and closed in the
family. Compactness gives simultaneous bounds for both directions. The
chosen parameters need not vary continuously over the entire base.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- Linear coordinates and a left inverse, both uniformly bounded. -/
structure Coordinates (P : X → E →L[ℝ] E) (J : Type*) [NormedAddCommGroup J]
    [NormedSpace ℝ J] where
  column : X → J →L[ℝ] E
  row : X → E →L[ℝ] J
  inject : ∀ x z, row x (column x z) = z
  project : ∀ x z, column x (row x z) = P x z
  upper : ∃ L : ℝ, 0 < L ∧ ∀ x, ‖column x‖ ≤ L
  lower : ∃ L : ℝ, 0 < L ∧ ∀ x, ‖row x‖ ≤ L

variable {P : X → E →L[ℝ] E}

theorem Coordinates.fixed (C : Coordinates P J) (x : X) (z : J) :
    P x (C.column x z) = C.column x z := by
  rw [← C.project, C.inject]

section Transport

variable [TopologicalSpace X] [CompleteSpace E]

private theorem nearby_transport (hc : Continuous P) (hp : ∀ x z, P x (P x z) = P x z)
    (a x : X) (e : E ≃L[ℝ] E) (he : ∀ z, e (P a z) = P x (e z)) :
    ∃ K : ℝ, ∀ᶠ y in 𝓝 x, ∃ T : E ≃L[ℝ] E, (∀ z, T (P a z) = P y (T z)) ∧
      ‖T.toContinuousLinearMap‖ ≤ K ∧ ‖T.symm.toContinuousLinearMap‖ ≤ K := by
  let A := e.toContinuousLinearMap.comp (P a)
  let B := e.toContinuousLinearMap - A
  let L := fun y ↦ (P y).comp A + (B - (P y).comp B)
  have hL : ContinuousAt L x :=
    (hc.continuousAt.clm_comp continuousAt_const).add
      (continuousAt_const.sub (hc.continuousAt.clm_comp continuousAt_const))
  have h₀ : L x = e.toContinuousLinearMap := by
    ext z
    change P x (e (P a z)) + ((e z - e (P a z)) - P x (e z - e (P a z))) = e z
    rw [he, map_sub, hp, sub_self, sub_zero, add_sub_cancel]
  have hdiag (y : X) (z : E) : L y (P a z) = P y (L y z) := by
    simp [L, A, B, hp]
  have hinv : (L x).IsInvertible := ⟨e, h₀.symm⟩
  have hi : ContinuousAt ContinuousLinearMap.inverse (L x) := by
    rw [h₀]
    exact (contDiffAt_map_inverse (n := 0) e).continuousAt
  let K := ‖L x‖ + ‖(L x).inverse‖ + 1
  have h₁ : ‖L x‖ < K := lt_add_of_le_of_pos (le_add_of_nonneg_right (norm_nonneg _)) one_pos
  have h₂ : ‖(L x).inverse‖ < K :=
    lt_add_of_le_of_pos (le_add_of_nonneg_left (norm_nonneg _)) one_pos
  refine ⟨K, ?_⟩
  filter_upwards [hL.tendsto.eventually hinv.eventually_nhds,
    hL.norm.eventually_lt continuousAt_const h₁,
    (hi.comp hL).norm.eventually_lt continuousAt_const h₂] with y hy hy₁ hy₂
  obtain ⟨T, hT⟩ := hy
  refine ⟨T, fun z ↦ ?_, ?_, ?_⟩
  · exact show T.toContinuousLinearMap (P a z) = P y (T.toContinuousLinearMap z) by
      rw [hT, hdiag]
  · rw [hT]
    exact hy₁.le
  · rw [← ContinuousLinearMap.inverse_equiv, hT]
    exact hy₂.le

/-- A connected family of projections admits intertwiners with
uniformly bounded norms and inverse norms on a compact base. -/
theorem bounded_transport [CompactSpace X] [PreconnectedSpace X]
    (hc : Continuous P) (hp : ∀ x z, P x (P x z) = P x z) (a : X) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, ∃ T : E ≃L[ℝ] E, (∀ z, T (P a z) = P x (T z)) ∧
      ‖T.toContinuousLinearMap‖ ≤ K ∧ ‖T.symm.toContinuousLinearMap‖ ≤ K := by
  let s : Set X := {x | ∃ T : E ≃L[ℝ] E, ∀ z, T (P a z) = P x (T z)}
  have hs : IsClopen s := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨_, h⟩ := nearby_transport hc hp x x (.refl ℝ E) (fun _ ↦ rfl)
      filter_upwards [h] with y hy
      obtain ⟨T, hT, _⟩ := hy
      rintro ⟨G, hG⟩
      apply hx
      refine ⟨G.trans T.symm, fun z ↦ T.injective ?_⟩
      change T (T.symm (G (P a z))) = T (P x (T.symm (G z)))
      rw [hT, T.apply_symm_apply, T.apply_symm_apply, hG]
    · rw [isOpen_iff_mem_nhds]
      rintro x ⟨e, he⟩
      obtain ⟨_, h⟩ := nearby_transport hc hp a x e he
      filter_upwards [h] with y hy
      obtain ⟨T, hT, _⟩ := hy
      exact ⟨T, hT⟩
  have hfull := hs.eq_univ ⟨a, .refl ℝ E, fun _ ↦ rfl⟩
  let U (K : ℝ) := {x | ∃ T : E ≃L[ℝ] E, (∀ z, T (P a z) = P x (T z)) ∧
    ‖T.toContinuousLinearMap‖ ≤ K ∧ ‖T.symm.toContinuousLinearMap‖ ≤ K}
  have hmono : Monotone U := by
    rintro k l h x ⟨T, ht, h₁, h₂⟩
    exact ⟨T, ht, h₁.trans h, h₂.trans h⟩
  have hcover : univ ⊆ ⋃ k, interior (U k) := by
    intro x _
    obtain ⟨e, he⟩ : x ∈ s := hfull.symm ▸ mem_univ x
    obtain ⟨k, hk⟩ := nearby_transport hc hp a x e he
    exact mem_iUnion.mpr ⟨k, mem_interior_iff_mem_nhds.mpr hk⟩
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover _ (fun _ ↦ isOpen_interior)
    hcover (Monotone.directed_le (fun _ _ h ↦ interior_mono (hmono h)))
  exact ⟨|k| + 1, by positivity, fun x ↦ hmono
    ((le_abs_self k).trans (le_add_of_nonneg_right zero_le_one))
    (interior_subset (hk (mem_univ x)))⟩

end Transport

/-- The fixed parameter space is the image at the reference center. -/
abbrev Fiber (P : X → E →L[ℝ] E) (a : X) := LinearMap.range (P a).toLinearMap

theorem coordinates [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    [CompleteSpace E] (hc : Continuous P) (hp : ∀ x z, P x (P x z) = P x z) (a : X) :
    Nonempty (Coordinates P (Fiber P a)) := by
  obtain ⟨K, hk, h⟩ := bounded_transport hc hp a
  choose T hT h₁ h₂ using h
  let L := (Fiber P a).subtypeL
  let B := (P a).rangeRestrict
  refine ⟨fun x ↦ (T x).toContinuousLinearMap.comp L,
    fun x ↦ B.comp (T x).symm.toContinuousLinearMap, ?_, ?_, ?_, ?_⟩
  · intro x z
    apply Subtype.ext
    change P a ((T x).symm (T x z.val)) = z.val
    rw [ContinuousLinearEquiv.symm_apply_apply]
    obtain ⟨y, hy⟩ := z.property
    change P a y = z.val at hy
    rw [← hy, hp]
  · intro x z
    change T x (P a ((T x).symm z)) = P x z
    rw [hT, ContinuousLinearEquiv.apply_symm_apply]
  · refine ⟨K * ‖L‖ + 1, by positivity, fun x ↦ ?_⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (h₁ x) (norm_nonneg _)).trans
        (le_add_of_nonneg_right zero_le_one))
  · refine ⟨‖B‖ * K + 1, by positivity, fun x ↦ ?_⟩
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (h₂ x) (norm_nonneg _)).trans
        (le_add_of_nonneg_right zero_le_one))


end SmoothDynamics.RankOne.Coarse
