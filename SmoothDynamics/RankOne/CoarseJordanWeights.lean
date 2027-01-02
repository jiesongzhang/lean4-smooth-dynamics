/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseCharacters
public import SmoothDynamics.RankOne.CoarseJordanRows
public import SmoothDynamics.RankOne.CoarseJordanSpan

/-!
# Canonical weights of a real invariant projection

Use just the ordinary characters seen by the supported complex rows.
On a nonzero projected space these give a nonempty finite set. Primary
decomposition supplies all the Jordan chains required for the norm bound.
-/

@[expose] public section

open Multiplicative Set

namespace SmoothDynamics.RankOne.Coarse

variable {k N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)} {L : LinearFlag Z N}

/-- The underlying algebraic action on complex rows. -/
noncomputable def rowAction (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)) :
    Multiplicative (Fin k → ℤ) →* Module.End ℂ (Z →L[ℝ] ℂ) where
  toFun g := (jordanPullback A g).toLinearMap
  map_one' := by rw [map_one, ContinuousLinearMap.toLinearMap_one]
  map_mul' g h := by rw [map_mul, ContinuousLinearMap.toLinearMap_mul]

/-- Logarithms of the moduli of the characters carried by the dual of a
single projected summand. -/
noncomputable def projectionWeights (L : LinearFlag Z N)
    (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)) (i : Fin N) :
    Set ((Fin k → ℝ) →L[ℝ] ℝ) :=
  characterWeight '' charactersIn (rowAction A) (projectionRows L i)

theorem projectionRows_invariant (hp : ∀ m, L.Preserved (A (ofAdd m))) (i : Fin N)
    (g : Multiplicative (Fin k → ℤ)) (u : Z →L[ℝ] ℂ) (hu : u ∈ projectionRows L i) :
    rowAction A g u ∈ projectionRows L i := by
  intro z
  have hg : L.Preserved (A g) := hp (toAdd g)
  change u (A g (L.P i.val z)) = u (A g z)
  rw [hg i i.isLt]
  exact hu _

private theorem primary_row_weight (χ : Multiplicative (Fin k → ℤ) →* ℂ) (u : Z →L[ℝ] ℂ)
    (he : ∀ i : Fin k, u ∈ (rowAction A (ofAdd (Pi.single i 1))).maxGenEigenspace
      (χ (ofAdd (Pi.single i 1)))) : IsJordanWeight (jordanPullback A) (characterWeight χ) u := by
  intro i
  let g := ofAdd (Pi.single i 1 : Fin k → ℤ)
  obtain ⟨d, hd⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (he i)
  refine ⟨χ g, d, (exp_characterWeight χ _).symm, ?_⟩
  change ((jordanPullback A g - χ g • 1) ^ d).toLinearMap u = 0
  rw [ContinuousLinearMap.toLinearMap_pow]
  exact hd

variable [FiniteDimensional ℝ Z]

private theorem row_finiteDimensional : FiniteDimensional ℂ (Z →L[ℝ] ℂ) :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ _

theorem projectionWeights_finite (L : LinearFlag Z N)
    (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)) (i : Fin N) :
    (projectionWeights L A i).Finite := by
  letI : FiniteDimensional ℂ (Z →L[ℝ] ℂ) := row_finiteDimensional
  exact (charactersIn_finite (rowAction A) (projectionRows L i)).image _

theorem projectionWeights_nonempty (hp : ∀ m, L.Preserved (A (ofAdd m)))
    {i : Fin N} (hn : L.P i.val ≠ 0) : (projectionWeights L A i).Nonempty := by
  letI : FiniteDimensional ℂ (Z →L[ℝ] ℂ) := row_finiteDimensional
  obtain ⟨χ, u, hu, hu₀, hχ⟩ := exists_character_in_submodule (rowAction A)
    (projectionRows_ne_bot hn) (projectionRows_invariant hp i)
  exact ⟨characterWeight χ, χ, ⟨u, hu, hu₀, hχ⟩, rfl⟩

/-- The primary decomposition on supported rows gives a presentation of
each projection, including its nilpotent components. -/
theorem JordanCoordinates.of_preserved (hp : ∀ m, L.Preserved (A (ofAdd m)))
    (hn : ∀ i : Fin N, L.P i.val ≠ 0) : JordanCoordinates L A (projectionWeights L A) := by
  letI : FiniteDimensional ℂ (Z →L[ℝ] ℂ) := row_finiteDimensional
  refine JordanCoordinates.of_rows (projectionWeights_finite L A)
    (fun i ↦ projectionWeights_nonempty hp (hn i)) fun i ↦ ?_
  let g (j : Fin k) := ofAdd (Pi.single j 1 : Fin k → ℤ)
  refine joint_primary_induction (rowAction A) g (projectionRows L i)
    (projectionRows_invariant hp i) _ fun χ hχ u _ he ↦ ?_
  exact (primary_row_weight (A := A) χ u he).mem_jordanRows (mem_image_of_mem _ hχ)

/-- On any invariant real flag with nonzero summands the canonical
weight estimate holds. No eigenbasis or growth hypothesis is required. -/
theorem WeightBound.of_preserved (hp : ∀ m, L.Preserved (A (ofAdd m)))
    (hn : ∀ i : Fin N, L.P i.val ≠ 0) : WeightBound L A (projectionWeights L A) :=
  WeightBound.of_jordan hp (JordanCoordinates.of_preserved hp hn)

end SmoothDynamics.RankOne.Coarse
