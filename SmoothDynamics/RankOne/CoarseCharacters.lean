/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseWeightCriterion
public import SmoothDynamics.RankOne.Directions
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Choose

/-!
# The model spectrum from the lattice generators

The logarithms of the character moduli on the standard generators
define the real weights. On the lattice their exponentials give exactly
the moduli of the eigenvalues of the complexified model. It suffices to
recognize one such weight on each slope. A joint generalized eigenvector
for the generators detects a weight without semisimplicity.
-/

@[expose] public section

open Function Set Multiplicative
open scoped TensorProduct

namespace SmoothDynamics.RankOne.Coarse

variable {k : ℕ}

/-- The additive character on the original integer lattice. -/
noncomputable def logCharacter (χ : Multiplicative (Fin k → ℤ) →* ℂ) :
    (Fin k → ℤ) →+ ℝ where
  toFun m := Real.log ‖χ (ofAdd m)‖
  map_zero' := by rw [ofAdd_zero, map_one, norm_one, Real.log_one]
  map_add' m n := by
    rw [ofAdd_add, map_mul, norm_mul]
    exact Real.log_mul (norm_ne_zero_iff.mpr (χ.toHomUnits (ofAdd m)).ne_zero)
      (norm_ne_zero_iff.mpr (χ.toHomUnits (ofAdd n)).ne_zero)

/-- Real linear extension from the standard generators. -/
noncomputable def characterWeight (χ : Multiplicative (Fin k → ℤ) →* ℂ) :
    (Fin k → ℝ) →L[ℝ] ℝ where
  toFun x := ∑ i, x i * logCharacter χ (Pi.single i 1)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]
  cont := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).mul continuous_const

theorem characterWeight_apply (χ : Multiplicative (Fin k → ℤ) →* ℂ) (m : Fin k → ℤ) :
    characterWeight χ (latticePoint m) = Real.log ‖χ (ofAdd m)‖ := by
  have hm : (∑ i, m i • (Pi.single i 1 : Fin k → ℤ)) = m := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  change (∑ i, (m i : ℝ) * logCharacter χ (Pi.single i 1)) = logCharacter χ m
  refine Eq.trans ?_ (congrArg (logCharacter χ) hm)
  rw [map_sum]
  simp only [map_zsmul, zsmul_eq_mul]

theorem exp_characterWeight (χ : Multiplicative (Fin k → ℤ) →* ℂ) (m : Fin k → ℤ) :
    Real.exp (characterWeight χ (latticePoint m)) = ‖χ (ofAdd m)‖ := by
  rw [characterWeight_apply]
  exact Real.exp_log (norm_pos_iff.mpr (χ.toHomUnits (ofAdd m)).ne_zero)

theorem characterWeight_eq (χ : Multiplicative (Fin k → ℤ) →* ℂ)
    (φ : (Fin k → ℝ) →L[ℝ] ℝ)
    (h : ∀ i, ‖χ (ofAdd (Pi.single i 1))‖ = Real.exp (φ (latticePoint (Pi.single i 1)))) :
    characterWeight χ = φ := by
  have he (i : Fin k) : logCharacter χ (Pi.single i 1) = φ (latticePoint (Pi.single i 1)) :=
    (congrArg Real.log (h i)).trans (Real.log_exp _)
  ext x
  have hx : (∑ i, x i • latticePoint (Pi.single i 1)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [latticePoint]
    · intro i _ hi
      simp [latticePoint, Pi.single_eq_of_ne hi.symm]
    · simp
  change (∑ i, x i * logCharacter χ (Pi.single i 1)) = φ x
  refine Eq.trans ?_ (congrArg φ hx)
  simp only [he, map_sum, map_smul, smul_eq_mul]

section Generalized

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The generator conditions for a single nonzero generalized weight vector
imply occurrence of the corresponding weight on a common eigenline. -/
theorem character_of_generator_powers (σ : Multiplicative (Fin k → ℤ) →* Module.End ℂ V)
    (φ : (Fin k → ℝ) →L[ℝ] ℝ) {x : V} (hx : x ≠ 0)
    (h : ∀ i : Fin k, ∃ (μ : ℂ) (d : ℕ), ‖μ‖ = Real.exp (φ (latticePoint (Pi.single i 1))) ∧
      ((σ (ofAdd (Pi.single i 1)) - μ • 1) ^ d) x = 0) :
    ∃ χ ∈ charactersIn σ ⊤, characterWeight χ = φ := by
  choose μ d hμ hd using h
  let g (i : Fin k) := ofAdd (Pi.single i 1 : Fin k → ℤ)
  let W := ⨅ i, (σ (g i)).maxGenEigenspace (μ i)
  have hn : W ≠ ⊥ := by
    have hw : x ∈ W := Submodule.mem_iInf.mpr fun i ↦
      (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨d i, hd i⟩
    intro he
    rw [he] at hw
    exact hx ((Submodule.mem_bot ℂ).mp hw)
  have hi (a) (z : V) (hz : z ∈ W) : σ a z ∈ W := by
    apply Submodule.mem_iInf.mpr
    intro i
    have hc : Commute (σ (g i)) (σ a) := by
      show σ (g i) * σ a = σ a * σ (g i)
      rw [← map_mul, ← map_mul, mul_comm]
    exact Module.End.mapsTo_maxGenEigenspace_of_comm hc (μ i) (Submodule.mem_iInf.mp hz i)
  obtain ⟨χ, y, hy, hy₀, hχ⟩ := exists_character_in_submodule σ hn hi
  refine ⟨χ, ⟨y, Submodule.mem_top, hy₀, hχ⟩, characterWeight_eq χ φ ?_⟩
  intro i
  have he : χ (g i) = μ i := by
    by_contra hne
    apply hy₀
    rw [← Submodule.mem_bot (R := ℂ), ← ((σ (g i)).disjoint_genEigenspace hne 1 ⊤).eq_bot]
    exact ⟨Module.End.mem_eigenspace_iff.mpr (hχ _), Submodule.mem_iInf.mp hy i⟩
  exact (congrArg (fun z : ℂ ↦ ‖z‖) he).trans (hμ i)

end Generalized

section Model

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (σ : Multiplicative (Fin k → ℤ) →* Module.End ℝ U)

/-- The complexification of the entire model action. -/
noncomputable def complexAction : Multiplicative (Fin k → ℤ) →* Module.End ℂ (ℂ ⊗[ℝ] U) where
  toFun g := (σ g).baseChange ℂ
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearMap.baseChange_mul]

/-- The real weights obtained from all simultaneous eigencharacters. -/
def spectralWeights : Set ((Fin k → ℝ) →L[ℝ] ℝ) :=
  characterWeight '' charactersIn (complexAction σ) ⊤

theorem spectralWeights_finite [FiniteDimensional ℝ U] : (spectralWeights σ).Finite :=
  (charactersIn_finite (complexAction σ) ⊤).image _

theorem mem_spectralWeights_of_generator_powers [FiniteDimensional ℝ U]
    (φ : (Fin k → ℝ) →L[ℝ] ℝ) {x : ℂ ⊗[ℝ] U} (hx : x ≠ 0)
    (h : ∀ i : Fin k, ∃ (μ : ℂ) (d : ℕ), ‖μ‖ = Real.exp (φ (latticePoint (Pi.single i 1))) ∧
      (((σ (ofAdd (Pi.single i 1))).baseChange ℂ - μ • 1) ^ d) x = 0) :
    φ ∈ spectralWeights σ :=
  character_of_generator_powers (complexAction σ) φ hx h

theorem eigenvalue_of_mem_spectralWeights {φ} (h : φ ∈ spectralWeights σ) (b : Fin k → ℤ) :
    ∃ μ : ℂ, Module.End.HasEigenvalue ((σ (ofAdd b)).baseChange ℂ) μ ∧
      ‖μ‖ = Real.exp (φ (latticePoint b)) := by
  obtain ⟨χ, ⟨x, _, hx, hχ⟩, rfl⟩ := h
  refine ⟨χ (ofAdd b), Module.End.hasEigenvalue_of_hasEigenvector (x := x) ?_,
    (exp_characterWeight χ b).symm⟩
  exact ⟨Module.End.mem_eigenspace_iff.mpr (hχ (ofAdd b)), hx⟩

/-- All elements are tested against the same finite set of weights. -/
theorem modelHyperbolic_iff_spectralWeights [FiniteDimensional ℝ U] (b : Fin k → ℤ) :
    ModelHyperbolic (σ (ofAdd b)) ↔ ∀ φ ∈ spectralWeights σ, φ (latticePoint b) ≠ 0 := by
  constructor
  · intro hb φ hφ hz
    obtain ⟨μ, hμ, he⟩ := eigenvalue_of_mem_spectralWeights σ hφ b
    exact hb μ hμ (by rw [he, hz, Real.exp_zero])
  · intro h μ hμ he
    obtain ⟨χ, hχ, heq⟩ := exists_character_of_eigenvalue (complexAction σ) (ofAdd b) hμ
    apply h (characterWeight χ) (mem_image_of_mem _ hχ)
    rw [characterWeight_apply, heq, he, Real.log_one]

end Model

end SmoothDynamics.RankOne.Coarse
