/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Positivity

/-!
# Grouping invariant projections

Positive and negative model weights select complementary blocks of a finite
splitting in the proof of Theorem A(i). None of the projections need be
orthogonal for the metric. The estimates keep track of the cost of adding
the contributions of the different blocks.
-/

@[expose] public section

open Bundle ContinuousLinearMap
open scoped Bundle

namespace SmoothDynamics.RankOne

variable {ι V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Sum the projections with labels in a chosen finite set. -/
noncomputable def block (p : ι → V →L[ℝ] V) (s : Finset ι) : V →L[ℝ] V :=
  ∑ i ∈ s, p i

theorem block_apply (p : ι → V →L[ℝ] V) (s : Finset ι) (v : V) :
    block p s v = ∑ i ∈ s, p i v := by
  simp only [block, sum_apply]

/-- Grouping preserves intertwining, including between different fibers. -/
theorem block_intertwines {A : V →L[ℝ] W} {p : ι → V →L[ℝ] V} {q : ι → W →L[ℝ] W}
    (h : ∀ i x, A (p i x) = q i (A x)) (s : Finset ι) (v : V) :
    A (block p s v) = block q s (A v) := by
  simp only [block_apply, map_sum, h]

/-- The block acts as the identity on its constituent summands. -/
theorem block_mem {p : ι → V →L[ℝ] V}
    (hfix : ∀ i v, p i (p i v) = p i v)
    (hkill : ∀ i j, i ≠ j → ∀ v, p i (p j v) = 0)
    {s : Finset ι} {j : ι} (hj : j ∈ s) (v : V) :
    block p s (p j v) = p j v := by
  rw [block_apply, Finset.sum_eq_single_of_mem j hj, hfix]
  exact fun i _ hij ↦ hkill i j hij v

theorem block_idempotent {p : ι → V →L[ℝ] V}
    (hfix : ∀ i v, p i (p i v) = p i v)
    (hkill : ∀ i j, i ≠ j → ∀ v, p i (p j v) = 0)
    (s : Finset ι) (v : V) : block p s (block p s v) = block p s v := by
  calc
    _ = block p s (∑ i ∈ s, p i v) := congrArg (block p s) (block_apply p s v)
    _ = ∑ i ∈ s, block p s (p i v) := map_sum (block p s) _ _
    _ = ∑ i ∈ s, p i v := Finset.sum_congr rfl fun _ hj ↦ block_mem hfix hkill hj v
    _ = _ := (block_apply _ _ _).symm

/-- The complementary labels recover the missing component. -/
theorem block_add_compl [Fintype ι] [DecidableEq ι] {p : ι → V →L[ℝ] V}
    (hsum : ∀ v, ∑ i, p i v = v) (s : Finset ι) (v : V) :
    block p s v + block p sᶜ v = v := by
  rw [block_apply, block_apply, Finset.sum_add_sum_compl, hsum]

/-- No bound on angles is implicit here. The individual estimates refer to the
whole projected operators, so they already include the projection costs. -/
theorem block_bound {p : ι → V →L[ℝ] V} {s : Finset ι} {b : ℝ}
    (A : V →L[ℝ] W) (v : V) (h : ∀ i ∈ s, ‖A (p i v)‖ ≤ b) :
    ‖A (block p s v)‖ ≤ s.card * b := by
  rw [block_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

section Bundle

variable {M : Type*} [TopologicalSpace M] {E : M → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Continuity in the local coordinates of the endomorphism bundle. -/
def ContinuousField (P : ∀ x, E x →L[ℝ] E x) : Prop :=
  ∀ a : M, ContinuousAt (fun x ↦ inCoordinates F E F E a x a x (P x)) a

/-- The coordinate definition agrees with continuity of the section in the
ordinary vector bundle topology. -/
theorem continuousField_iff (P : ∀ x, E x →L[ℝ] E x) :
    ContinuousField F P ↔ Continuous (fun x ↦
      (⟨x, P x⟩ : TotalSpace (F →L[ℝ] F) (fun z ↦ E z →L[ℝ] E z))) := by
  rw [continuous_iff_continuousAt]
  apply forall_congr'
  intro x
  rw [continuousAt_hom_bundle]
  exact ⟨fun h ↦ ⟨continuousAt_id, h⟩, fun h ↦ h.2⟩

theorem continuousField_block {P : ι → ∀ x, E x →L[ℝ] E x}
    (h : ∀ i, ContinuousField F (P i)) (s : Finset ι) :
    ContinuousField F (fun x ↦ block (fun i ↦ P i x) s) := by
  intro a
  have he (x : M) :
      inCoordinates F E F E a x a x (block (fun i ↦ P i x) s) =
      ∑ i ∈ s, inCoordinates F E F E a x a x (P i x) := by
    ext v
    simp only [inCoordinates, comp_apply, sum_apply, block_apply, map_sum]
  simp_rw [he]
  exact tendsto_finsetSum s fun i _ ↦ h i a

end Bundle

end SmoothDynamics.RankOne
