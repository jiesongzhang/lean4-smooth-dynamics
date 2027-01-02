/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CompactPlaqueFamily
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Choose

/-!
# Completing a compact family of surjections to linear coordinates

The extra coordinates can be chosen on a neighborhood of each index.
We pass to a uniform bound by compactness, without assuming that the
bundle of kernels is globally trivial.
-/

@[expose] public section

open Filter Function Metric Module Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι E Y V : Type*} [TopologicalSpace ι] [CompactSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem linear_completion
    (hd : finrank ℝ E = finrank ℝ Y + finrank ℝ V)
    {L : E →L[ℝ] Y} (hs : Surjective L) :
    ∃ R : E →L[ℝ] V, Injective (L.prod R) := by
  let T := L.toLinearMap
  have hr : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hs
  have hdim : finrank ℝ T.ker = finrank ℝ V := by
    have h := T.finrank_range_add_finrank_ker
    rw [hr, finrank_top, hd] at h
    exact Nat.add_left_cancel h
  obtain ⟨W, hW⟩ := T.ker.exists_isCompl
  let A := LinearEquiv.ofFinrankEq T.ker V hdim
  let R := A.toLinearMap.comp (T.ker.projectionOnto W hW)
  refine ⟨R.toContinuousLinearMap, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro v hv
  have hv₁ : v ∈ T.ker := congrArg Prod.fst hv
  have hv₂ : A (T.ker.projectionOnto W hW v) = 0 := congrArg Prod.snd hv
  have h : T.ker.projectionOnto W hW v = 0 := A.injective (hv₂.trans (map_zero _).symm)
  rw [Submodule.projectionOnto_apply_left hW (⟨v, hv₁⟩ : T.ker)] at h
  exact congrArg Subtype.val h

/-- A local estimate monotone in its constant has a common constant
on a compact parameter space. -/
theorem compact_bound_of_local {P : ι → ℝ → Prop}
    (hmono : ∀ i, Monotone (P i)) (h : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in 𝓝 i, P j C) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, P j C := by
  let p (s : Set ι) := ∃ C : ℝ, 0 < C ∧ ∀ j ∈ s, P j C
  suffices h : p univ by
    obtain ⟨C, hC, hp⟩ := h
    exact ⟨C, hC, fun j ↦ hp j (mem_univ _)⟩
  refine isCompact_univ.induction_on (p := p) ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C, hC, hp⟩
    exact ⟨C, hC, fun j hj ↦ hp j (hst hj)⟩
  · rintro s t ⟨C, hC, hp⟩ ⟨D, _, hq⟩
    refine ⟨max C D, lt_max_of_lt_left hC, fun j hj ↦ ?_⟩
    exact hj.elim (fun hj ↦ hmono j (le_max_left _ _) (hp j hj))
      (fun hj ↦ hmono j (le_max_right _ _) (hq j hj))
  · intro i _
    obtain ⟨C, hC, hp⟩ := h i
    exact ⟨{j | P j C}, mem_nhdsWithin_of_mem_nhds hp, C, hC, fun _ hj ↦ hj⟩

/-- A continuous family remains uniformly bounded below on a neighborhood
of any parameter where the map is injective. -/
theorem compact_lower_at_injective {G : ι → E →L[ℝ] Y} (hG : Continuous G)
    {i : ι} (hi : Injective (G i)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in 𝓝 i, ∀ v, ‖v‖ ≤ K * ‖G j v‖ := by
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  let s := G ⁻¹' closedBall (G i) r
  have hsc : IsCompact s := (isClosed_closedBall.preimage hG).isCompact
  let : CompactSpace s := isCompact_iff_compactSpace.mp hsc
  have hc' : Continuous (fun p : s × E ↦ G p.1 p.2) :=
    (hG.comp (continuous_subtype_val.comp continuous_fst)).clm_apply continuous_snd
  obtain ⟨K, hK, hk⟩ := compact_uniform_lower (L := fun j : s ↦ G j) hc'
    (fun j ↦ hr' j.property)
  refine ⟨K, hK, ?_⟩
  have hmem : s ∈ 𝓝 i := hG.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hr)
  filter_upwards [hmem] with j hj
  exact hk ⟨j, hj⟩

/-- Vertical coordinate maps with uniformly bounded norm and a uniform
lower bound for the completed differentials. -/
theorem uniform_linear_completion (hd : finrank ℝ E = finrank ℝ Y + finrank ℝ V)
    {L : ι → E →L[ℝ] Y} (hc : Continuous L) (hs : ∀ i, Surjective (L i)) :
    ∃ (R : ι → E →L[ℝ] V) (K : ℝ), 0 < K ∧ (∀ i, ‖R i‖ ≤ K) ∧
      ∀ i v, ‖v‖ ≤ K * ‖(L i v, R i v)‖ := by
  let P (i : ι) (C : ℝ) := ∃ R : E →L[ℝ] V, ‖R‖ ≤ C ∧ ∀ v, ‖v‖ ≤ C * ‖(L i v, R v)‖
  have hm (i) : Monotone (P i) := by
    rintro a b hab ⟨R, hR, hv⟩
    exact ⟨R, hR.trans hab,
      fun v ↦ (hv v).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩
  have hl (i) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in 𝓝 i, P j C := by
    obtain ⟨R, hR⟩ := linear_completion hd (hs i)
    let G := fun j ↦ (L j).prod R
    have hG : Continuous G := by
      have he : G = fun j ↦ (ContinuousLinearMap.inl ℝ Y V).comp (L j) +
          (ContinuousLinearMap.inr ℝ Y V).comp R := by
        funext j
        ext v <;> simp [G]
      rw [he]
      exact (continuous_const.clm_comp hc).add continuous_const
    obtain ⟨K, hK, hk⟩ := compact_lower_at_injective hG hR
    refine ⟨max K ‖R‖, lt_max_of_lt_left hK, ?_⟩
    filter_upwards [hk] with j hj
    exact ⟨R, le_max_right _ _, fun v ↦ (hj v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  obtain ⟨K, hK, hk⟩ := compact_bound_of_local hm hl
  choose R hR h using hk
  exact ⟨R, K, hK, hR, h⟩

end SmoothDynamics.RankOne
