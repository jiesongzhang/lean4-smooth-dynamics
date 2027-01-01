/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.LocalFrames
public import SmoothDynamics.RankOne.Splitting
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Projections built from a uniformly transverse system of plaques

At each point, sum the differentials of the plaque parametrizations.
A bounded decomposition of vectors and pointwise independence yield
the canonical projections. Local frames of the same subspaces then
prove continuity. The chosen parametrizations themselves need not vary
continuously with the base point.
-/

@[expose] public section

open Bundle Function Filter Topology
open scoped Bundle

namespace SmoothDynamics.RankOne

variable {X ι : Type*} [Fintype ι] {J : ι → Type*}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    {B : ∀ i x, J i →L[ℝ] E x}

/-- A pointwise direct sum with a common bound for recovering the
parameters. No continuous frame on the entire base is required. -/
structure TransverseFrame (B : ∀ i x, J i →L[ℝ] E x) : Prop where
  independent : ∀ x, Injective (assembleFrame J (fun i ↦ B i x))
  decompose : ∃ K : ℝ, 0 ≤ K ∧ ∀ x (v : E x), ∃ u : ∀ i, J i,
    (∑ i, B i x (u i)) = v ∧ ∀ i, ‖u i‖ ≤ K * ‖v‖

namespace TransverseFrame

variable (h : TransverseFrame B)
include h

theorem span (x : X) (v : E x) : ∃ u : ∀ i, J i, ∑ i, B i x (u i) = v := by
  obtain ⟨_, _, hd⟩ := h.decompose
  obtain ⟨u, hu, _⟩ := hd x v
  exact ⟨u, hu⟩

theorem onto (x : X) : Surjective (assembleFrame J (fun i ↦ B i x)) := by
  intro v
  obtain ⟨u, hu⟩ := h.span x v
  exact ⟨u, (assembleFrame_apply _ _ _).trans hu⟩

variable [∀ i, CompleteSpace (J i)] [∀ x, CompleteSpace (E x)]

/-- The inverse recovers the unique parameters at each point. -/
noncomputable def basisMap (x : X) : (∀ i, J i) ≃L[ℝ] E x :=
  ContinuousLinearEquiv.ofBijective (assembleFrame J (fun i ↦ B i x))
    (LinearMap.ker_eq_bot.mpr (h.independent x)) (LinearMap.range_eq_top.mpr (h.onto x))

/-- Projection onto a single summand along all the other summands. -/
noncomputable def projection (i : ι) (x : X) : E x →L[ℝ] E x :=
  (B i x).comp ((ContinuousLinearMap.proj i).comp (h.basisMap x).symm.toContinuousLinearMap)

theorem projection_apply (i : ι) (x : X) (v : E x) :
    h.projection i x v = B i x ((h.basisMap x).symm v i) := rfl

theorem projection_column [DecidableEq ι] (i j : ι) (x : X) (v : J j) :
    h.projection i x (B j x v) = if i = j then B j x v else 0 := by
  have hh : (h.basisMap x).symm (B j x v) = Pi.single j v :=
    (h.basisMap x).symm_apply_eq.mpr (assembleFrame_single J (fun k ↦ B k x) j v).symm
  rw [h.projection_apply, hh]
  split_ifs with hij
  · subst j
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hij, map_zero]

theorem idempotent (x : X) (i : ι) (v : E x) :
    h.projection i x (h.projection i x v) = h.projection i x v := by
  classical
  rw [h.projection_apply i x v, h.projection_column, ite_eq_left rfl]

theorem annihilate (x : X) (i j : ι) (hij : i ≠ j) (v : E x) :
    h.projection i x (h.projection j x v) = 0 := by
  classical
  rw [h.projection_apply j x v, h.projection_column, ite_eq_right hij]

theorem total (x : X) (v : E x) : ∑ i, h.projection i x v = v := by
  simp_rw [h.projection_apply]
  exact (assembleFrame_apply J (fun i ↦ B i x) _).symm.trans ((h.basisMap x).apply_symm_apply v)

/-- Recovery of projected tangent vectors, with one bound independent
of the center of the chart and the choice of summand. -/
theorem lifting (i : ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x (v : E x), ∃ u : J i,
      B i x u = h.projection i x v ∧ ‖u‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hk, hd⟩ := h.decompose
  refine ⟨K, hk, fun x v ↦ ?_⟩
  obtain ⟨u, hu, hbound⟩ := hd x v
  have hh : (h.basisMap x).symm v = u :=
    (h.basisMap x).symm_apply_eq.mpr (hu.symm.trans (assembleFrame_apply J _ _).symm)
  exact ⟨u i, by rw [h.projection_apply, hh], hbound i⟩

/-- Invariance of the individual subspaces implies equivariance of
all the canonical projections. -/
theorem natural {x y : X} (T : E x →L[ℝ] E y)
    (ht : ∀ j (w : J j), ∃ z, T (B j x w) = B j y z) (i : ι) (v : E x) :
    T (h.projection i x v) = h.projection i y (T v) := by
  classical
  obtain ⟨u, rfl⟩ := h.span x v
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨z, hz⟩ := ht j (u j)
  rw [h.projection_column, hz, h.projection_column]
  split <;> simp [hz]

variable [TopologicalSpace X] (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace (TotalSpace D E)] [FiberBundle D E] [VectorBundle ℝ D E]

/-- Continuity follows from continuous local parametrizations of the
same tangent subspaces. The local frames are normalized only at the
point at which continuity is proved. -/
theorem continuous (hl : ∀ a, ∃ L : ∀ i x, J i →L[ℝ] E x,
    (∀ i, ContinuousAt (fun x ↦
      ((trivializationAt D E a).continuousLinearMapAt ℝ x).comp (L i x)) a) ∧
    (∀ i, L i a = B i a) ∧
    ∀ᶠ x in 𝓝 a, ∀ i (v : J i), ∃ w, L i x v = B i x w) :
    ∀ i, ContinuousField D (h.projection i) := by
  classical
  apply continuousField_of_summand_frames J D
  intro a
  obtain ⟨L, hc, he, hr⟩ := hl a
  refine ⟨L, hc, ?_, ?_, ?_⟩
  · intro i u w hw
    rw [he] at hw
    have hh : Pi.single i u = (Pi.single i w : ∀ i, J i) := by
      apply h.independent a
      rw [assembleFrame_single, assembleFrame_single, hw]
    simpa using congrFun hh i
  · simp_rw [he]
    exact h.span a
  · filter_upwards [hr] with x hx
    intro i j v
    obtain ⟨w, hw⟩ := hx j v
    rw [hw, h.projection_column]

end TransverseFrame

end SmoothDynamics.RankOne
