/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SpanningRegularity
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Choosing a frame from spanning velocities

The set of available velocities may contain redundancies. Starting
from a spanning set at a single point, extract a basis there and
continue its columns to a small ball. Invertibility and a uniform
bound on the inverse then follow from continuity.
-/

@[expose] public section

open Metric Set Filter Topology Module
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite collection of families can be placed on a common ball. -/
theorem UniformlySmooth.assemble {ι κ : Type*} [Finite κ] {f : κ → ι → E → F}
    (h : ∀ i, UniformlySmooth (f i)) :
    UniformlySmooth (fun j : ι × κ ↦ f j.2 j.1) := by
  unfold UniformlySmooth at h
  choose R hR hs hb using h
  have H : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r < R i :=
    eventually_all.mpr fun i ↦ (gt_mem_nhds (hR i) : ∀ᶠ r in 𝓝 0, r < R i).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨r, hr, hrR⟩ := (eventually_mem_nhdsWithin.and H).exists
  refine ⟨r, hr, fun j ↦ (hs j.2 j.1).mono (ball_subset_ball (hrR j.2).le), fun k ↦ ?_⟩
  choose C _ hC using fun i ↦ hb i k
  obtain ⟨B, hB⟩ := Finite.bddAbove_range C
  refine ⟨max 1 B, lt_max_of_lt_left zero_lt_one, fun j x hx ↦ ?_⟩
  exact (hC j.2 j.1 x (ball_subset_ball (hrR j.2).le hx)).trans
    ((hB (mem_range_self _)).trans (le_max_right _ _))

/-- Extract a basis from an arbitrary spanning family, allowing
the zero-dimensional case. -/
theorem basis_in_spanning [FiniteDimensional ℝ E] {V : Set E}
    (h : Submodule.span ℝ V = ⊤) :
    ∃ (d : ℕ) (b : Basis (Fin d) ℝ E), ∀ i, b i ∈ V := by
  classical
  obtain ⟨s, hs, ht, hi⟩ := exists_linearIndependent ℝ V
  have hsp : ⊤ ≤ Submodule.span ℝ (range (Subtype.val : s → E)) := by
    simp [ht, h]
  let := hi.finite
  let := Fintype.ofFinite s
  refine ⟨_, (Basis.mk hi hsp).reindex (Fintype.equivFin s), fun i ↦ ?_⟩
  rw [Basis.reindex_apply, Basis.mk_apply]
  exact hs (Subtype.property _)

omit [NormedSpace ℝ E] in
private theorem continuous_velocity {U : Set E} {a : E} {K η : ℝ} {v : E → E}
    (hU : U ∈ 𝓝 a) (hη : 0 < η)
    (hv : ∀ x ∈ U, ∀ y ∈ U, ‖v y - v x‖ ≤ K * dist y x ^ η) :
    ContinuousAt v a := by
  have ht : ContinuousAt (fun x ↦ K * dist x a ^ η) a :=
    continuousAt_const.mul ((continuousAt_id.dist continuousAt_const).rpow_const
      (.inr hη.le))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_mem_set.mpr hU).mono (hv a (mem_of_mem_nhds hU))) ?_
  simpa only [dist_self, Real.zero_rpow hη.ne', mul_zero] using ht.tendsto

/-- Continue a basis by Hölder columns. On a sufficiently small
neighborhood both operator norms have a common bound. -/
theorem frame_from_columns {U : Set E} {a : E} {d : ℕ} (b : Basis (Fin d) ℝ E)
    (v : Fin d → E → E) (hU : U ∈ 𝓝 a) (ha : ∀ i, v i a = b i)
    {K : Fin d → ℝ} {η : ℝ} (hη : 0 < η)
    (hv : ∀ i, ∀ x ∈ U, ∀ y ∈ U, ‖v i y - v i x‖ ≤ K i * dist y x ^ η) :
    ∃ (r M : ℝ) (A : E → (Fin d → ℝ) ≃L[ℝ] E), 0 < r ∧ 1 ≤ M ∧ ball a r ⊆ U ∧
      (∀ i, K i ≤ M) ∧ ∀ x ∈ ball a r,
        ‖(A x).toContinuousLinearMap‖ ≤ M ∧ ‖(A x).symm.toContinuousLinearMap‖ ≤ M ∧
          ∀ i : Fin d, A x (Pi.single i 1) = v i x := by
  classical
  let P (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L (x : E) := ∑ i, (P i).smulRight (v i x)
  have he (x : E) (w : Fin d → ℝ) : L x w = ∑ i, w i • v i x := by
    simp only [L, P, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  have hL : ContinuousAt L a := by
    apply tendsto_finsetSum Finset.univ
    intro i _
    exact ((ContinuousLinearMap.smulRightL ℝ (Fin d → ℝ) E (P i)).continuous.continuousAt.comp
      (continuous_velocity hU hη (hv i)))
  have h₀ : b.equivFunL.symm.toContinuousLinearMap = L a := by
    ext w
    rw [he]
    change b.equivFun.symm w = _
    simp only [b.equivFun_symm_apply, ha]
  have hI : (L a).IsInvertible := ⟨_, h₀⟩
  have hJ : ContinuousAt ContinuousLinearMap.inverse (L a) := by
    rw [← h₀]
    exact (contDiffAt_map_inverse (n := 0) b.equivFunL.symm).continuousAt
  obtain ⟨B, hB⟩ := Finite.bddAbove_range K
  let M := max (max 1 B) (max ‖L a‖ ‖(L a).inverse‖ + 1)
  have h₁ : ‖L a‖ < M :=
    lt_max_of_lt_right ((le_max_left _ _).trans_lt (lt_add_one _))
  have h₂ : ‖(L a).inverse‖ < M :=
    lt_max_of_lt_right ((le_max_right _ _).trans_lt (lt_add_one _))
  have hh : ∀ᶠ x in 𝓝 a, x ∈ U ∧ (L x).IsInvertible ∧ ‖L x‖ < M ∧ ‖(L x).inverse‖ < M :=
    (eventually_mem_set.mpr hU).and ((hL.tendsto.eventually hI.eventually_nhds).and
      ((hL.norm.eventually (gt_mem_nhds h₁)).and
        ((hJ.comp hL).norm.eventually (gt_mem_nhds h₂))))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hh
  let := (⟨b.equivFunL.symm⟩ : Nonempty ((Fin d → ℝ) ≃L[ℝ] E))
  choose! A hA using fun x (hx : x ∈ ball a r) ↦ (h (mem_ball.mp hx)).2.1
  refine ⟨r, M, A, hr, (le_max_left _ _).trans (le_max_left _ _),
    fun _ hx ↦ (h (mem_ball.mp hx)).1, ?_, fun x hx ↦ ?_⟩
  · exact fun i ↦ (hB (mem_range_self i)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · obtain ⟨hb, hc⟩ := (h (mem_ball.mp hx)).2.2
    rw [← hA x hx, ContinuousLinearMap.inverse_equiv] at hc
    refine ⟨(hA x hx ▸ hb.le : ‖(A x).toContinuousLinearMap‖ ≤ M), hc.le, fun i ↦ ?_⟩
    change (A x).toContinuousLinearMap _ = _
    rw [hA x hx, he]
    simp [Pi.single_apply]

end SmoothDynamics.RankOne
