/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import ErgodicTheory.Entropy.Conditional.ChainRuleSigmaAlgebra
public import ErgodicTheory.Entropy.Conditional.JointPullback
public import ErgodicTheory.Entropy.Conditional.Mono
public import ErgodicTheory.Entropy.FactorGeneratorSaturate

/-!
# Recovering finite observations from a common code

Write `A_j` for the pullback of `A` at time `j`. If the next σ-algebra
contains both `A_j` and the current symbol, the chain rule pays for the
symbol from the drop in the uncertainty of a fixed code `Q`, plus the
uncertainty remaining after the code is known. A finite approximation
`R` splits this last term into a static approximation error and the cost
of recovering `R` at time `j`. Summing charges the code only once.
-/

@[expose] public section

open MeasureTheory ErgodicTheory.Entropy

namespace SmoothDynamicsErgodic

variable {X I J K : Type*} {A : MeasurableSpace X} [mX : MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    [Fintype I] [Fintype J] [Fintype K]

/-- Exchange the two observations in the conditional chain rule. -/
theorem condEntropy_add_condEntropy_sup (hA : A ≤ mX)
    (P : MeasurePartition μ I) (Q : MeasurePartition μ K) :
    condEntropy μ A P.cells + condEntropy μ (A ⊔ generatedSigmaAlgebra μ P) Q.cells =
      condEntropy μ A Q.cells + condEntropy μ (A ⊔ generatedSigmaAlgebra μ Q) P.cells := by
  rw [sup_comm A _, sup_comm A _, ← condEntropy_join_eq_sup hA P Q,
    ← condEntropy_join_eq_sup hA Q P, condEntropy_def, condEntropy_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only []
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [joinCells_apply, joinCells_apply, Set.inter_comm]

/-- Recovering an approximation costs its remaining uncertainty plus the
static error in predicting the desired observation from it. -/
theorem condEntropy_le_recovery (hA : A ≤ mX)
    (P : MeasurePartition μ I) (R : MeasurePartition μ J) :
    condEntropy μ A P.cells ≤ condEntropy μ (generatedSigmaAlgebra μ R) P.cells +
      condEntropy μ A R.cells := by
  have hm := condEntropy_mono_of_le le_sup_right (sup_le hA (generatedSigmaAlgebra_le R)) P
  rw [add_comm]
  exact (le_add_of_nonneg_right condEntropy_nonneg).trans
    ((condEntropy_add_condEntropy_sup hA P R).le.trans (add_le_add le_rfl hm))

private theorem recovery_step (hA : A ≤ mX) (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ I) (R : MeasurePartition μ J) (Q : MeasurePartition μ K)
    (hstep : A ⊔ generatedSigmaAlgebra μ P ≤ A.comap T) (j : ℕ) :
    condEntropy μ A P.cells + condEntropy μ (A.comap (T^[j+1])) Q.cells ≤
      condEntropy μ (A.comap (T^[j])) Q.cells +
        (condEntropy μ (generatedSigmaAlgebra μ R) P.cells +
          condEntropy μ (A.comap (T^[j]) ⊔ generatedSigmaAlgebra μ Q)
            (R.pulledBack (hT.iterate j)).cells) := by
  have hle (i : ℕ) : A.comap (T^[i]) ≤ mX :=
    (MeasurableSpace.comap_mono hA).trans (hT.iterate i).measurable.comap_le
  have hnext : A.comap (T^[j]) ⊔ generatedSigmaAlgebra μ (P.pulledBack (hT.iterate j)) ≤
      A.comap (T^[j+1]) := by
    rw [comap_generatedSigmaAlgebra_pulledBack, ← MeasurableSpace.comap_sup,
      Function.iterate_succ', ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hstep
  rw [← condEntropy_comap_pullback hA hT j P]
  refine (add_le_add le_rfl (condEntropy_mono_of_le hnext (hle _) Q)).trans ?_
  rw [← MeasurePartition.pulledBack_cells (hT.iterate j) P,
    condEntropy_add_condEntropy_sup (hle j) _ Q]
  refine add_le_add le_rfl ?_
  have h := condEntropy_le_recovery (sup_le (hle j) (generatedSigmaAlgebra_le Q))
    (P.pulledBack (hT.iterate j)) (R.pulledBack (hT.iterate j))
  rw [comap_generatedSigmaAlgebra_pulledBack, MeasurePartition.pulledBack_cells,
    condEntropy_comap_pullback (generatedSigmaAlgebra_le R) hT j] at h
  exact h

/-- Finite-time recovery, retaining the uncertainty of the code at the
final time. An inclusion of σ-algebras suffices for this estimate. -/
theorem recovery_with_remainder (hA : A ≤ mX) (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ I) (R : MeasurePartition μ J) (Q : MeasurePartition μ K)
    (hstep : A ⊔ generatedSigmaAlgebra μ P ≤ A.comap T) (n : ℕ) :
    n * condEntropy μ A P.cells + condEntropy μ (A.comap (T^[n])) Q.cells ≤
      condEntropy μ A Q.cells + n * condEntropy μ (generatedSigmaAlgebra μ R) P.cells +
        ∑ j ∈ Finset.range n, condEntropy μ (A.comap (T^[j]) ⊔ generatedSigmaAlgebra μ Q)
          (R.pulledBack (hT.iterate j)).cells := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, Finset.sum_range_succ]
    linarith only [ih, recovery_step hA hT P R Q hstep n]

/-- Bound the entropy of `n` successive observations by the initial code
cost, the static approximation errors and the recovery errors. -/
theorem recovery (hA : A ≤ mX) (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ I) (R : MeasurePartition μ J) (Q : MeasurePartition μ K)
    (hstep : A.comap T = A ⊔ generatedSigmaAlgebra μ P) (n : ℕ) :
    n * condEntropy μ A P.cells ≤
      condEntropy μ A Q.cells + n * condEntropy μ (generatedSigmaAlgebra μ R) P.cells +
        ∑ j ∈ Finset.range n, condEntropy μ (A.comap (T^[j]) ⊔ generatedSigmaAlgebra μ Q)
          (R.pulledBack (hT.iterate j)).cells :=
  (le_add_of_nonneg_right condEntropy_nonneg).trans
    (recovery_with_remainder hA hT P R Q hstep.ge n)

/-- A uniform error per recovered symbol gives a linear total error. -/
theorem recovery_uniform (hA : A ≤ mX) (hT : MeasurePreserving T μ μ)
    (P : MeasurePartition μ I) (R : MeasurePartition μ J) (Q : MeasurePartition μ K)
    (hstep : A.comap T = A ⊔ generatedSigmaAlgebra μ P) (n : ℕ) {ε : ℝ}
    (hε : ∀ j < n, condEntropy μ (A.comap (T^[j]) ⊔ generatedSigmaAlgebra μ Q)
      (R.pulledBack (hT.iterate j)).cells ≤ ε) :
    n * condEntropy μ A P.cells ≤
      condEntropy μ A Q.cells + n * condEntropy μ (generatedSigmaAlgebra μ R) P.cells +
        n * ε := by
  refine (recovery hA hT P R Q hstep n).trans (add_le_add le_rfl ?_)
  exact (Finset.sum_le_sum fun j hj => hε j (Finset.mem_range.mp hj)).trans_eq (by simp)

end SmoothDynamicsErgodic
