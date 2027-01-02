/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseJordanPowers
public import SmoothDynamics.RankOne.CoarseWeights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint generalized weights for a lattice representation

Only the positive standard generators are tested. Propagate each generalized
eigenvector equation under the other generators, then multiply the individual
power bounds. All signs and the polynomial loss are obtained in the proof.
-/

@[expose] public section

open Multiplicative

namespace SmoothDynamics.RankOne.Coarse

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ρ : Multiplicative (Fin k → ℤ) →* (E →L[ℂ] E)}
    {φ : (Fin k → ℝ) →L[ℝ] ℝ} {x : E}

/-- The log moduli on the standard generators are prescribed by the weight.
The nilpotence index can vary with the generator and the vector. -/
def IsJordanWeight (ρ : Multiplicative (Fin k → ℤ) →* (E →L[ℂ] E))
    (φ : (Fin k → ℝ) →L[ℝ] ℝ) (x : E) : Prop :=
  ∀ i : Fin k, ∃ (μ : ℂ) (d : ℕ), ‖μ‖ = Real.exp (φ (latticePoint (Pi.single i 1))) ∧
    ((ρ (ofAdd (Pi.single i 1)) - μ • 1) ^ d) x = 0

private theorem jordan_nsmul (ρ : Multiplicative (Fin k → ℤ) →* (E →L[ℂ] E))
    (g : Fin k → ℤ) {μ : ℂ} (hμ : ‖μ‖ = Real.exp (φ (latticePoint g))) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : E), ((ρ (ofAdd g) - μ • 1) ^ d) x = 0 →
      ‖ρ (ofAdd (n • g)) x‖ ≤
        C * (1 + (n : ℝ)) ^ d * Real.exp (φ (latticePoint (n • g))) * ‖x‖ := by
  obtain ⟨C, hC, h⟩ := jordan_power_bound (ρ (ofAdd g))
    (μ := μ) (by rw [hμ]; exact Real.exp_pos _) d
  refine ⟨C, hC, fun n x hx ↦ ?_⟩
  rw [ofAdd_nsmul, map_pow, latticePoint_nsmul, map_smul, smul_eq_mul,
    Real.exp_nat_mul, ← hμ]
  exact h x hx n

/-- A single polynomial bound works for all integral powers on a fixed
generalized eigenspace. -/
private theorem jordan_zsmul (ρ : Multiplicative (Fin k → ℤ) →* (E →L[ℂ] E))
    (g : Fin k → ℤ) {μ : ℂ} (hμ : ‖μ‖ = Real.exp (φ (latticePoint g))) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (x : E), ((ρ (ofAdd g) - μ • 1) ^ d) x = 0 →
      ‖ρ (ofAdd (n • g)) x‖ ≤
        C * (1 + ‖(n : ℝ)‖) ^ d * Real.exp (φ (latticePoint (n • g))) * ‖x‖ := by
  have h₁ : ρ (ofAdd (-g)) * ρ (ofAdd g) = 1 := by
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
  have h₂ : ρ (ofAdd g) * ρ (ofAdd (-g)) = 1 := by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  have hm : μ ≠ 0 := norm_pos_iff.mp (by rw [hμ]; exact Real.exp_pos _)
  have hi : ‖μ⁻¹‖ = Real.exp (φ (latticePoint (-g))) := by
    rw [norm_inv, hμ, latticePoint_neg, map_neg, Real.exp_neg]
  obtain ⟨C, hC, hc⟩ := jordan_nsmul ρ g hμ d
  obtain ⟨D, hD, hd⟩ := jordan_nsmul ρ (-g) hi d
  refine ⟨C + D, add_nonneg hC hD, fun n y hy ↦ ?_⟩
  obtain ⟨r, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [natCast_zsmul, Int.cast_natCast, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine (hc r y hy).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
      (Real.exp_pos _).le) (norm_nonneg _)
  · rw [neg_smul, natCast_zsmul, ← smul_neg, Int.cast_neg, norm_neg,
      Int.cast_natCast, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine (hd r y (jordan_inverse h₁ h₂ hm hy)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity))
      (Real.exp_pos _).le) (norm_nonneg _)

private theorem jordan_invariant {g : Fin k → ℤ} {μ : ℂ} {d : ℕ}
    (hx : ((ρ (ofAdd g) - μ • 1) ^ d) x = 0) (m : Fin k → ℤ) :
    ((ρ (ofAdd g) - μ • 1) ^ d) (ρ (ofAdd m) x) = 0 := by
  have hc : Commute (ρ (ofAdd g) - μ • 1) (ρ (ofAdd m)) := by
    change (ρ (ofAdd g) - μ • 1) * ρ (ofAdd m) = ρ (ofAdd m) * (ρ (ofAdd g) - μ • 1)
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      ← map_mul, ← map_mul, mul_comm (ofAdd g)]
  rw [← mul_apply_eq_comp, (hc.pow_left d).eq, mul_apply_eq_comp, hx, map_zero]

private def latticePart (s : Finset (Fin k)) (m : Fin k → ℤ) : Fin k → ℤ :=
  ∑ j ∈ s, m j • (Pi.single j 1 : Fin k → ℤ)

private theorem latticePart_univ (m : Fin k → ℤ) : latticePart Finset.univ m = m := by
  ext i
  unfold latticePart
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one]
  · intro j _ hji
    rw [Pi.smul_apply, Pi.single_eq_of_ne hji.symm, smul_zero]

private theorem latticePoint_sum (m n : Fin k → ℤ) :
    latticePoint (m + n) = latticePoint m + latticePoint n := by
  ext i
  simp [latticePoint]

private theorem IsJordanWeight.partial_bound (hx : IsJordanWeight ρ φ x)
    (s : Finset (Fin k)) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ m : Fin k → ℤ, ‖ρ (ofAdd (latticePart s m)) x‖ ≤
      C * (1 + ‖latticePoint m‖) ^ d * Real.exp (φ (latticePoint (latticePart s m))) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨‖x‖, 0, norm_nonneg _, fun m ↦ ?_⟩
    have hz : latticePoint (0 : Fin k → ℤ) = 0 := by ext i; simp [latticePoint]
    simp [latticePart, hz]
  | @insert i s his ih =>
    obtain ⟨μ, d, hμ, he⟩ := hx i
    obtain ⟨C, hC, hc⟩ := jordan_zsmul ρ _ hμ d
    obtain ⟨B, e, hB, hb⟩ := ih
    refine ⟨C * B, d + e, mul_nonneg hC hB, fun m ↦ ?_⟩
    have ha : latticePart (insert i s) m = m i • (Pi.single i 1 : Fin k → ℤ) +
        latticePart s m := Finset.sum_insert his
    have hi : ‖(m i : ℝ)‖ ≤ ‖latticePoint m‖ := norm_le_pi_norm (latticePoint m) i
    rw [ha, ofAdd_add, map_mul, mul_apply_eq_comp]
    refine (hc (m i) _ (jordan_invariant he (latticePart s m))).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hi 1) d) hC)
      (Real.exp_pos _).le) (hb m) (norm_nonneg _) (by positivity)).trans ?_
    rw [pow_add, latticePoint_sum, map_add, Real.exp_add]
    exact le_of_eq (by ring)

/-- The lattice estimate on one joint generalized vector. The vector,
eigenvalue phases, nilpotence indices and representation are unrestricted. -/
theorem IsJordanWeight.bound (hx : IsJordanWeight ρ φ x) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ m : Fin k → ℤ, ‖ρ (ofAdd m) x‖ ≤
      C * (1 + ‖latticePoint m‖) ^ d * Real.exp (φ (latticePoint m)) := by
  simpa only [latticePart_univ] using hx.partial_bound Finset.univ

end SmoothDynamics.RankOne.Coarse
