/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseJordanSeparate
public import SmoothDynamics.RankOne.CoarseJordanWeights
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Idempotents

/-!
# Detecting a nonzero invariant projection on common rows

An idempotent commuting with the action is detected by ordinary common
eigenfunctionals. This permits tests of orthogonality and completeness
without any diagonalizability assumption on the representation.
-/

@[expose] public section

open Multiplicative

namespace SmoothDynamics.RankOne.Coarse

variable {k : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)}
    {χ : Multiplicative (Fin k → ℤ) →* ℂ} {f : Z →L[ℝ] ℂ}

theorem eigenrow_iff : Eigenrow A χ f ↔ ∀ g, rowAction A g f = χ g • f := by
  refine ⟨fun h g ↦ ContinuousLinearMap.ext (h g), fun h g z ↦ ?_⟩
  exact congrArg (fun u : Z →L[ℝ] ℂ ↦ u z) (h g)

theorem Eigenrow.character (h : Eigenrow A χ f) (hf : f ≠ 0) :
    χ ∈ charactersIn (rowAction A) ⊤ :=
  ⟨f, Submodule.mem_top, hf, eigenrow_iff.mp h⟩

theorem CentralProjection.sum {ι : Type*} [Fintype ι] {P : ι → Module.End ℝ Z}
    (hp : ∀ i, CentralProjection A (P i)) (ho : Pairwise (fun i j ↦ P i * P j = 0)) :
    CentralProjection A (∑ i, P i) := by
  have h : OrthogonalIdempotents P := ⟨fun i ↦ (hp i).idem, ho⟩
  refine ⟨h.isIdempotentElem_sum, fun T hT ↦ ?_⟩
  change (∑ i, P i) * T = T * (∑ i, P i)
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ((hp i).central T hT).eq

variable [FiniteDimensional ℝ Z] {P : Module.End ℝ Z}

/-- A nonzero central idempotent fixes a nonzero common eigenrow. -/
theorem CentralProjection.detect (h : CentralProjection A P) (hn : P ≠ 0) :
    ∃ (χ : Multiplicative (Fin k → ℤ) →* ℂ) (f : Z →L[ℝ] ℂ),
      f ≠ 0 ∧ Eigenrow A χ f ∧ ∀ z, f (P z) = f z := by
  let : FiniteDimensional ℂ (Z →L[ℝ] ℂ) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let V : Submodule ℂ (Z →L[ℝ] ℂ) :=
    { carrier := {u | ∀ z, u (P z) = u z}
      zero_mem' := fun _ ↦ rfl
      add_mem' := by
        intro u v hu hv z
        exact congrArg₂ (· + ·) (hu z) (hv z)
      smul_mem' := by
        intro c u hu z
        exact congrArg (c • ·) (hu z) }
  have hv : V ≠ ⊥ := by
    obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
      by_contra! he
      exact hn (LinearMap.ext he)
    obtain ⟨u, hu⟩ := Module.Projective.exists_dual_ne_zero ℝ hx
    let v := Complex.ofRealCLM.comp (u.comp P).toContinuousLinearMap
    have he : v ∈ V := by
      intro z
      change (u (P (P z)) : ℂ) = (u (P z) : ℂ)
      rw [← mul_apply_eq_comp, h.idem.eq]
    intro hbot
    rw [hbot] at he
    have h₀ : (u (P x) : ℂ) = 0 :=
      congrArg (fun w : Z →L[ℝ] ℂ ↦ w x) ((Submodule.mem_bot ℂ).mp he)
    exact hu (Complex.ofReal_eq_zero.mp h₀)
  have hi (g) (u) (hu : u ∈ V) : rowAction A g u ∈ V := by
    intro z
    change u (A g (P z)) = u (A g z)
    rw [← h.equivariant]
    exact hu _
  obtain ⟨χ, u, hu, hu₀, hχ⟩ := exists_character_in_submodule (rowAction A) hv hi
  exact ⟨χ, u, hu₀, eigenrow_iff.mpr hχ, hu⟩

theorem CentralProjection.eq_zero (h : CentralProjection A P)
    (hz : ∀ (χ : Multiplicative (Fin k → ℤ) →* ℂ) (f : Z →L[ℝ] ℂ),
      f ≠ 0 → Eigenrow A χ f → ∀ z, f (P z) = 0) : P = 0 := by
  by_contra hn
  obtain ⟨χ, u, hu, he, hfix⟩ := h.detect hn
  exact hu (ContinuousLinearMap.ext fun z ↦ (hfix z).symm.trans (hz χ u hu he z))

end SmoothDynamics.RankOne.Coarse
