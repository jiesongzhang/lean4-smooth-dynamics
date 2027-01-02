/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseDecay
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Separating coarse slopes by a ray

A wall through one slope has strictly negative weights on every
later slope. Finiteness gives a single negative upper bound, including
when no later weights occur.
-/

@[expose] public section

open Set

namespace SmoothDynamics.RankOne.Coarse

/-- Strict negativity on a finite set of weights gives a common negative
upper bound along the chosen ray. -/
theorem negative_ray_bound {k : ℕ} (W : Set ((Fin k → ℝ) →L[ℝ] ℝ))
    (hf : W.Finite) (v : Fin k → ℝ) (hv : ∀ φ ∈ W, φ v < 0) :
    ∃ c : ℝ, c < 0 ∧ ∀ φ ∈ W, φ v ≤ c := by
  by_cases h : W.Nonempty
  · obtain ⟨φ, hφ, hmax⟩ := hf.toFinset.exists_max_image (fun ψ ↦ ψ v)
      (hf.toFinset_nonempty.mpr h)
    exact ⟨φ v, hv φ (hf.mem_toFinset.mp hφ),
      fun ψ hψ ↦ hmax ψ (hf.mem_toFinset.mpr hψ)⟩
  · exact ⟨-1, neg_one_lt_zero, fun φ hφ ↦ (h ⟨φ, hφ⟩).elim⟩

/-- The same estimate simultaneously on a finite family of weight sets. -/
theorem family_ray_bound {k N : ℕ} (W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ))
    (hf : ∀ i, (W i).Finite) (v : Fin k → ℝ) (hv : ∀ j, ∀ φ ∈ W j, φ v < 0) :
    ∃ c : ℝ, c < 0 ∧ ∀ j, ∀ φ ∈ W j, φ v ≤ c := by
  obtain ⟨c, hc, h⟩ := negative_ray_bound (⋃ j, W j) (finite_iUnion hf) v (by
    intro φ hφ
    obtain ⟨j, hj⟩ := mem_iUnion.mp hφ
    exact hv j φ hj)
  exact ⟨c, hc, fun j φ hφ ↦ h φ (mem_iUnion.mpr ⟨j, hφ⟩)⟩

/-- Uniform negativity for a prescribed ray on the tail of the ordered slopes. -/
theorem tail_ray_bound {k N : ℕ} (W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ))
    (hf : ∀ i, (W i).Finite) (v : Fin k → ℝ) (i : Fin N)
    (hv : ∀ j : Fin N, i < j → ∀ φ ∈ W j, φ v < 0) :
    ∃ c : ℝ, c < 0 ∧ ∀ j : Fin N, i < j → ∀ φ ∈ W j, φ v ≤ c := by
  let U := ⋃ j : {j : Fin N // i < j}, W j
  have hu : U.Finite := finite_iUnion fun j ↦ hf j
  have hh (φ) (hφ : φ ∈ U) : φ v < 0 := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hφ
    exact hv j j.property φ hj
  obtain ⟨c, hc, h⟩ := negative_ray_bound U hu v hh
  exact ⟨c, hc, fun j hj φ hφ ↦ h φ (mem_iUnion.mpr ⟨⟨j, hj⟩, hφ⟩)⟩

/-- The ray through the chosen wall has zero weights on that wall
and a uniform negative gap on all later slopes. -/
theorem separating_ray {k N : ℕ} (W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ))
    (hf : ∀ i, (W i).Finite) (a w : Fin k → ℝ) (s : Fin N → ℝ)
    (hs : StrictAnti s) (ha : ∀ i, ∀ φ ∈ W i, φ a < 0)
    (he : ∀ i, ∀ φ ∈ W i, φ w + s i * φ a = 0) (i : Fin N) :
    ∃ (v : Fin k → ℝ) (c : ℝ), c < 0 ∧ (∀ φ ∈ W i, φ v = 0) ∧
      ∀ j : Fin N, i < j → ∀ φ ∈ W j, φ v ≤ c := by
  let v := w + s i • a
  have hv (j : Fin N) (hj : i < j) (φ) (hφ : φ ∈ W j) : φ v < 0 := by
    dsimp only [v]
    rw [map_add, map_smul, smul_eq_mul]
    linarith only [mul_lt_mul_of_neg_right (hs hj) (ha j φ hφ), he j φ hφ]
  obtain ⟨c, hc, ht⟩ := tail_ray_bound W hf v i hv
  refine ⟨v, c, hc, fun φ hφ ↦ ?_, ht⟩
  dsimp only [v]
  rw [map_add, map_smul, smul_eq_mul, he i φ hφ]

end SmoothDynamics.RankOne.Coarse
