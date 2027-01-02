/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseJordan
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Reconstructing a real projection from its complex coordinates

A row is supported on a projection if it factors through that projection.
To reconstruct the projection it suffices to treat these rows by complex
linear combinations of joint primary vectors. Real linear maps out of
the complex line incorporate both real and imaginary parts.
-/

@[expose] public section

open Multiplicative Set

namespace SmoothDynamics.RankOne.Coarse

variable {k N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)}
    {W : Set ((Fin k → ℝ) →L[ℝ] ℝ)} {L : LinearFlag Z N}

/-- The complex linear subspace of rows fixed by precomposition with
the indicated real projection. -/
def projectionRows (L : LinearFlag Z N) (i : Fin N) : Submodule ℂ (Z →L[ℝ] ℂ) where
  carrier := {u | ∀ z, u (L.P i.val z) = u z}
  zero_mem' := fun _ ↦ rfl
  add_mem' := by
    intro u v hu hv z
    exact congrArg₂ (· + ·) (hu z) (hv z)
  smul_mem' := by
    intro c u hu z
    exact congrArg (c • ·) (hu z)

/-- A real map assembled from finitely many generalized eigenfunctionals. -/
def JordanSum (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z))
    (W : Set ((Fin k → ℝ) →L[ℝ] ℝ)) (p : Z → Z) : Prop :=
  ∃ (r : ℕ) (φ : Fin r → (Fin k → ℝ) →L[ℝ] ℝ)
    (u : Fin r → Z →L[ℝ] ℂ) (F : Fin r → ℂ →L[ℝ] Z),
    (∀ j, φ j ∈ W) ∧ (∀ j, IsJordanWeight (jordanPullback A) (φ j) (u j)) ∧
    ∀ z, p z = ∑ j, F j (u j z)

private theorem JordanSum.zero : JordanSum A W 0 := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun z ↦ ?_⟩
  simp

private theorem JordanSum.add {p q : Z → Z} (hp : JordanSum A W p)
    (hq : JordanSum A W q) : JordanSum A W (p + q) := by
  obtain ⟨m, φ, u, F, hφ, hu, hf⟩ := hp
  obtain ⟨n, ψ, v, G, hψ, hv, hg⟩ := hq
  refine ⟨m + n, Fin.append φ ψ, Fin.append u v, Fin.append F G, ?_, ?_, fun z ↦ ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hφ j
    | right j => rw [Fin.append_right]; exact hψ j
  · intro i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left, Fin.append_left]; exact hu j
    | right j => rw [Fin.append_right, Fin.append_right]; exact hv j
  · rw [Pi.add_apply, hf, hg, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

private theorem JordanSum.sum {ι : Type*} {p : ι → Z → Z} (s : Finset ι)
    (h : ∀ i, JordanSum A W (p i)) : JordanSum A W (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact JordanSum.zero
  | @insert i s his ih => rw [Finset.sum_insert his]; exact (h i).add ih

/-- Rows whose composition with every real-linear output map can be
expressed by finitely many generalized eigenfunctionals. -/
def jordanRows (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z))
    (W : Set ((Fin k → ℝ) →L[ℝ] ℝ)) : Submodule ℂ (Z →L[ℝ] ℂ) where
  carrier := {u | ∀ F : ℂ →L[ℝ] Z, JordanSum A W (fun z ↦ F (u z))}
  zero_mem' := by
    intro F
    have he : (fun _ : Z ↦ F 0) = 0 := by funext z; exact map_zero F
    change JordanSum A W (fun _ ↦ F 0)
    rw [he]
    exact JordanSum.zero
  add_mem' := by
    intro u v hu hv F
    have he : (fun z ↦ F ((u + v) z)) = (fun z ↦ F (u z)) + (fun z ↦ F (v z)) := by
      funext z
      exact map_add F _ _
    rw [he]
    exact (hu F).add (hv F)
  smul_mem' := by
    intro c u hu F
    exact hu (F.comp (c • ContinuousLinearMap.id ℝ ℂ))

theorem IsJordanWeight.mem_jordanRows {φ : (Fin k → ℝ) →L[ℝ] ℝ}
    {u : Z →L[ℝ] ℂ} (hu : IsJordanWeight (jordanPullback A) φ u) (hφ : φ ∈ W) :
    u ∈ jordanRows A W := by
  intro F
  refine ⟨1, fun _ ↦ φ, fun _ ↦ u, fun _ ↦ F, fun _ ↦ hφ, fun _ ↦ hu, fun z ↦ ?_⟩
  simp

variable [FiniteDimensional ℝ Z]

private noncomputable def realRow (L : LinearFlag Z N) (i : Fin N)
    (j : Fin (Module.finrank ℝ Z)) : Z →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (((Module.finBasis ℝ Z).coord j).toContinuousLinearMap.comp
    (L.P i.val))

private theorem realRow_mem (L : LinearFlag Z N) (i : Fin N)
    (j : Fin (Module.finrank ℝ Z)) : realRow L i j ∈ projectionRows L i := by
  intro z
  change Complex.ofRealCLM (((Module.finBasis ℝ Z).coord j) (L.P i.val (L.P i.val z))) = _
  rw [L.fixed i.isLt]
  rfl

private theorem projection_reconstruct (L : LinearFlag Z N) (i : Fin N) :
    (L.P i.val : Z → Z) =
      ∑ j, fun z ↦ (Complex.reCLM.smulRight (Module.finBasis ℝ Z j)) (realRow L i j z) := by
  funext z
  rw [Finset.sum_apply]
  exact ((Module.finBasis ℝ Z).sum_repr (L.P i.val z)).symm

theorem projectionRows_ne_bot {i : Fin N} (hn : L.P i.val ≠ 0) : projectionRows L i ≠ ⊥ := by
  intro hbot
  have he (j) : realRow L i j = 0 := by
    have h := realRow_mem L i j
    rw [hbot] at h
    exact (Submodule.mem_bot ℂ).mp h
  apply hn
  apply ContinuousLinearMap.ext
  intro z
  have h := congrFun (projection_reconstruct L i) z
  simpa only [Finset.sum_apply, he, zero_apply, map_zero, Finset.sum_const_zero] using h

/-- It suffices to decompose the supported rows, with no choice of an
eigenbasis or of complex coordinates in the input data. -/
theorem JordanCoordinates.of_rows {S : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ)}
    (hf : ∀ i, (S i).Finite) (hn : ∀ i, (S i).Nonempty)
    (hr : ∀ i : Fin N, projectionRows L i ≤ jordanRows A (S i)) : JordanCoordinates L A S := by
  refine ⟨hf, hn, fun i ↦ ?_⟩
  change JordanSum A (S i) (L.P i.val)
  rw [projection_reconstruct]
  exact JordanSum.sum _ fun j ↦ hr i (realRow_mem L i j) _

end SmoothDynamics.RankOne.Coarse
