/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseJordanPartition
public import SmoothDynamics.RankOne.CoarseOrderingData

/-!
# The coarse real flag of a contracting lattice representation

Label the row characters by their weights normalized on the contracting
element. The resulting projections are real, commute with the action and
group exactly the positive proportionality classes of weights.
-/

@[expose] public section

open Function Multiplicative Set

namespace SmoothDynamics.RankOne.Coarse

variable {k N : ℕ} {Z α : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)}
    {w : (Multiplicative (Fin k → ℤ) →* ℂ) → α} {v : Fin N → α}
    {P : Fin N → Module.End ℝ Z}

namespace RowPartition

/-- The finite family of real idempotents written in the indexing
convention of the slope retraction argument. -/
noncomputable def flag (h : RowPartition A w v P) : LinearFlag Z N where
  P i := if hi : i < N then LinearMap.toContinuousLinearMap (P ⟨i, hi⟩) else 0
  cross := by
    intro i j hi hj hij z
    rw [dite_eq_left hi, dite_eq_left hj]
    have hne : (⟨i, hi⟩ : Fin N) ≠ ⟨j, hj⟩ := fun he ↦ hij (congrArg Fin.val he)
    exact LinearMap.congr_fun (h.orthogonal hne) z
  total := by
    intro z
    rw [← Fin.sum_univ_eq_sum_range]
    have he : (∑ i, P i) z = z := by rw [h.total, one_apply_eq_self]
    rw [LinearMap.sum_apply] at he
    refine Eq.trans ?_ he
    apply Finset.sum_congr rfl
    intro i _
    rw [dite_eq_left i.isLt, LinearMap.coe_toContinuousLinearMap']

theorem flag_projection (h : RowPartition A w v P) (i : Fin N) :
    h.flag.P i.val = LinearMap.toContinuousLinearMap (P i) := by
  simp [flag, i.isLt]

theorem flag_nonzero (h : RowPartition A w v P) (i : Fin N) : h.flag.P i.val ≠ 0 := by
  rw [h.flag_projection]
  intro he
  exact h.nonzero i (congrArg (fun T : Z →L[ℝ] Z ↦ T.toLinearMap) he)

theorem flag_preserved (h : RowPartition A w v P) (g) : h.flag.Preserved (A g) := by
  intro i hi z
  rw [h.flag_projection ⟨i, hi⟩]
  exact ((h.central ⟨i, hi⟩).equivariant g z).symm

theorem label (h : RowPartition A w v P) (i : Fin N) {χ}
    (hχ : χ ∈ charactersIn (rowAction A) (projectionRows h.flag i)) : w χ = v i := by
  obtain ⟨f, hfix, hf, he⟩ := hχ
  by_contra hne
  apply hf
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hz : f (h.flag.P i.val z) = f z := hfix z
  rw [h.flag_projection] at hz
  exact hz.symm.trans (h.kill i χ f hf (eigenrow_iff.mpr he) hne z)

end RowPartition

private noncomputable def normalizedWeight (a : Fin k → ℤ)
    (φ : (Fin k → ℝ) →L[ℝ] ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  (-(φ (latticePoint a)))⁻¹ • φ

private theorem normalizedWeight_smul (a : Fin k → ℤ) (φ : (Fin k → ℝ) →L[ℝ] ℝ)
    {t : ℝ} (ht : 0 < t) : normalizedWeight a (t • φ) = normalizedWeight a φ := by
  unfold normalizedWeight
  rw [smul_apply, smul_eq_mul, ← mul_neg, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- An unordered coarse splitting is automatic on every finite-dimensional
real summand with a contracting lattice element. -/
theorem exists_projection_flag (A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z))
    (a : Fin k → ℤ) (ha : gelfandRadius (A (ofAdd a)).toContinuousLinearMap < 1) :
    ∃ (N : ℕ) (L : LinearFlag Z N),
      (∀ i : Fin N, L.P i.val ≠ 0) ∧
      (∀ m, L.Preserved (A (ofAdd m))) ∧
      (∀ i, ∀ φ ∈ projectionWeights L A i, φ (latticePoint a) < 0) ∧
      (∀ i, ∀ φ ∈ projectionWeights L A i, ∀ ψ ∈ projectionWeights L A i,
        ∃ t : ℝ, 0 < t ∧ ψ = t • φ) ∧
      (∀ i j, i ≠ j → ∀ φ ∈ projectionWeights L A i, ∀ ψ ∈ projectionWeights L A j,
        ∀ t : ℝ, 0 < t → ψ ≠ t • φ) := by
  let w (χ : Multiplicative (Fin k → ℤ) →* ℂ) := normalizedWeight a (characterWeight χ)
  have hw (χ ψ : Multiplicative (Fin k → ℤ) →* ℂ) (he : ∀ g, ‖ψ g‖ = ‖χ g‖) :
      w ψ = w χ := by
    have h : characterWeight ψ = characterWeight χ :=
      characterWeight_eq ψ _ fun i ↦ by rw [exp_characterWeight, he]
    exact congrArg (normalizedWeight a) h
  obtain ⟨N, v, P, h⟩ := RowPartition.exists_of_moduli A w hw
  have hlabel (i : Fin N) (φ) (hφ : φ ∈ projectionWeights h.flag A i) :
      normalizedWeight a φ = v i := by
    obtain ⟨χ, hχ, rfl⟩ := hφ
    exact h.label i hχ
  have hneg := projectionWeights_negative h.flag ha
  refine ⟨N, h.flag, h.flag_nonzero, fun m ↦ h.flag_preserved (ofAdd m), hneg, ?_, ?_⟩
  · intro i φ hφ ψ hψ
    exact proportional_of_normalized (hneg i φ hφ) (hneg i ψ hψ)
      ((hlabel i φ hφ).trans (hlabel i ψ hψ).symm)
  · intro i j hij φ hφ ψ hψ t ht he
    apply hij
    apply h.inj
    rw [← hlabel i φ hφ, ← hlabel j ψ hψ, he, normalizedWeight_smul a φ ht]

end SmoothDynamics.RankOne.Coarse
