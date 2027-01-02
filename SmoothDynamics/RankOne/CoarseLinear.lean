/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseMarking
public import SmoothDynamics.RankOne.CoarseEndpoint

/-!
# Linear slope decomposition and its topological transport

There is no regularity condition on any nonlinear projection. The
topological endpoint laws follow from pairwise annihilation and the
identity decomposition in model logarithm coordinates.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordered linear projections before transport to a smooth plaque.
Only indices below N are used. -/
structure LinearFlag (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) where
  P : ℕ → E →L[ℝ] E
  cross : ∀ i j, i < N → j < N → i ≠ j → ∀ z, P i (P j z) = 0
  total : ∀ z, ∑ i ∈ Finset.range N, P i z = z

namespace LinearFlag

variable (L : LinearFlag E N) {i : ℕ} {A : E ≃L[ℝ] E}

theorem fixed (hi : i < N) (z : E) : L.P i (L.P i z) = L.P i z := by
  have h := L.total (L.P i z)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
    (fun j hj hji ↦ L.cross j i (Finset.mem_range.mp hj) hi hji z)] at h
  exact h

/-- An automorphism preserves the ordered decomposition. -/
def Preserved (A : E ≃L[ℝ] E) : Prop :=
  ∀ i, i < N → ∀ z, A (L.P i z) = L.P i (A z)

theorem Preserved.inverse {L : LinearFlag E N} (h : L.Preserved A) :
    L.Preserved A.symm := by
  intro i hi z
  apply A.injective
  rw [h i hi, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem Preserved.power {L : LinearFlag E N} (h : L.Preserved A) (n : ℕ) :
    L.Preserved (A ^ n) := by
  intro i hi z
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change A ((A ^ n) (L.P i z)) = L.P i (A ((A ^ n) z))
    rw [ih, h i hi]

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] (H : Marking X E F)

/-- All endpoint selectors, ordered as in the linear decomposition. -/
def selectors (i : ℕ) := H.selector (L.P i)

theorem apply_chart (i : ℕ) (x : X) (z : E) :
    L.selectors H i x (H.chart x z) = H.chart x (L.P i z) :=
  H.select _ _ _

theorem endpoints : Endpoints (L.selectors H) N := by
  refine ⟨fun i _ ↦ H.selector_holder _, Eventually.of_forall ?_, Eventually.of_forall ?_⟩
  · intro w x i hi
    obtain ⟨z, rfl⟩ := (H.chart x).surjective w
    rw [L.apply_chart, L.apply_chart, L.fixed hi]
    refine ⟨fun j hj ↦ ?_, rfl⟩
    rw [L.apply_chart, L.cross j i (hj.trans hi) hi hj.ne, H.zero]
  · intro w x hw
    obtain ⟨z, rfl⟩ := (H.chart x).surjective w
    have hz : z = 0 := by
      rw [← L.total z]
      refine Finset.sum_eq_zero fun i hi ↦ (H.chart x).injective ?_
      rw [H.zero, ← L.apply_chart]
      exact hw i (Finset.mem_range.mp hi)
    rw [hz, H.zero]

theorem transports (h : L.Preserved A) (σ : X → X) :
    Transports (L.selectors H) N σ (fun x ↦ H.change σ A x) := by
  refine Eventually.of_forall fun w x i hi ↦ ?_
  obtain ⟨z, rfl⟩ := (H.chart x).surjective w
  dsimp only
  rw [L.apply_chart, H.change_apply, H.change_apply, h i hi, L.apply_chart]

end LinearFlag


end SmoothDynamics.RankOne.Coarse
