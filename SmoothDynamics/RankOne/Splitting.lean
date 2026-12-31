/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Blocks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Hyperbolic splitting by the signs of the weights

The last step in the proof of Theorem A(i) groups the continuous coarse
projections over an arbitrary normed vector bundle. The linear maps below are
the forward and backward derivatives of iterates in the application. We do not
assume a trivialization of the bundle.
-/

@[expose] public section

open Bundle

namespace SmoothDynamics.RankOne

variable {M : Type*} {E : M → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]

/-- Invariance under a family of linear maps over forward iterates. -/
def IntertwinesIterates (f : M → M) (A : ∀ n : ℕ, ∀ x, E x →L[ℝ] E (f^[n] x))
    (P : ∀ x, E x →L[ℝ] E x) : Prop :=
  ∀ n x v, A n x (P x v) = P (f^[n] x) (A n x v)

/-- Uniform exponential contraction of the images of a projection field.
The norm on the right is that of the input, before projection. -/
def ContractsField (f : M → M) (A : ∀ n : ℕ, ∀ x, E x →L[ℝ] E (f^[n] x))
    (P : ∀ x, E x →L[ℝ] E x) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ q < 1 ∧
    ∀ n x v, ‖A n x (P x v)‖ ≤ C * q ^ n * ‖v‖

variable {ι : Type*} {f : M → M} {A : ∀ n : ℕ, ∀ x, E x →L[ℝ] E (f^[n] x)}
    {P : ι → ∀ x, E x →L[ℝ] E x}

theorem IntertwinesIterates.block (h : ∀ i, IntertwinesIterates f A (P i)) (s : Finset ι) :
    IntertwinesIterates f A (fun x ↦ RankOne.block (fun i ↦ P i x) s) :=
  fun n x v ↦ block_intertwines (p := fun i ↦ P i x) (q := fun i ↦ P i (f^[n] x))
    (A := A n x) (fun i ↦ h i n x) s v

/-- A finite group of contracting directions has a common rate. The empty
group is allowed, with zero prefactor. -/
theorem ContractsField.block (s : Finset ι) (h : ∀ i ∈ s, ContractsField f A (P i)) :
    ContractsField f A (fun x ↦ RankOne.block (fun i ↦ P i x) s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, ?_⟩
    intro n x v
    simp [RankOne.block]
  | @insert i s his ih =>
    obtain ⟨C, q, hc, hq, hq', h1⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨D, r, hd, hr, hr', h2⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    refine ⟨C + D, max q r, add_nonneg hc hd, lt_max_of_lt_left hq,
      max_lt hq' hr', ?_⟩
    intro n x v
    have hb : RankOne.block (fun j ↦ P j x) (insert i s) v =
        P i x v + RankOne.block (fun j ↦ P j x) s v := by
      rw [block_apply, Finset.sum_insert his, block_apply]
    rw [hb, map_add, add_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((h1 n x v).trans ?_) ((h2 n x v).trans ?_))
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le (le_max_left q r) n) hc)
        (norm_nonneg v)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_max_right q r) n) hd)
        (norm_nonneg v)

section Hyperbolic

variable [TopologicalSpace M] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- A continuous splitting by two complementary projections. The forward
family acts over the iterates of the base equivalence and the other over the
inverse iterates. Applied to derivatives this is the hyperbolicity condition. -/
structure HyperbolicSplitting (g : M ≃ M)
    (B : ∀ n : ℕ, ∀ x, E x →L[ℝ] E (g^[n] x))
    (D : ∀ n : ℕ, ∀ x, E x →L[ℝ] E (g.symm^[n] x))
    (S U : ∀ x, E x →L[ℝ] E x) : Prop where
  stable_continuous : ContinuousField F S
  unstable_continuous : ContinuousField F U
  stable_projection : ∀ x v, S x (S x v) = S x v
  unstable_projection : ∀ x v, U x (U x v) = U x v
  complementary : ∀ x v, S x v + U x v = v
  stable_forward : IntertwinesIterates g B S
  stable_backward : IntertwinesIterates g.symm D S
  unstable_forward : IntertwinesIterates g B U
  unstable_backward : IntertwinesIterates g.symm D U
  stable_contraction : ContractsField g B S
  unstable_contraction : ContractsField g.symm D U

/-- Assemble a hyperbolic splitting on a bundle from signed contraction on
continuous invariant summands. The partition is arbitrary, so it may be
chosen afresh for each regular element of the acting lattice. -/
theorem hyperbolic_of_blocks [Fintype ι] [DecidableEq ι] (g : M ≃ M)
    (B : ∀ n : ℕ, ∀ x, E x →L[ℝ] E (g^[n] x))
    (D : ∀ n : ℕ, ∀ x, E x →L[ℝ] E (g.symm^[n] x))
    (p : ι → ∀ x, E x →L[ℝ] E x)
    (hc : ∀ i, ContinuousField F (p i))
    (hf : ∀ x i v, p i x (p i x v) = p i x v)
    (hk : ∀ x i j, i ≠ j → ∀ v, p i x (p j x v) = 0)
    (ht : ∀ x v, ∑ i, p i x v = v)
    (hb : ∀ i, IntertwinesIterates g B (p i))
    (hd : ∀ i, IntertwinesIterates g.symm D (p i))
    (s : Finset ι)
    (hs : ∀ i ∈ s, ContractsField g B (p i))
    (hu : ∀ i ∈ sᶜ, ContractsField g.symm D (p i)) :
    HyperbolicSplitting F g B D (fun x ↦ block (fun i ↦ p i x) s)
      (fun x ↦ block (fun i ↦ p i x) sᶜ) where
  stable_continuous := continuousField_block F hc s
  unstable_continuous := continuousField_block F hc sᶜ
  stable_projection x := block_idempotent (p := fun i ↦ p i x) (hf x) (hk x) s
  unstable_projection x := block_idempotent (p := fun i ↦ p i x) (hf x) (hk x) sᶜ
  complementary x := block_add_compl (p := fun i ↦ p i x) (ht x) s
  stable_forward := IntertwinesIterates.block hb s
  stable_backward := IntertwinesIterates.block hd s
  unstable_forward := IntertwinesIterates.block hb sᶜ
  unstable_backward := IntertwinesIterates.block hd sᶜ
  stable_contraction := ContractsField.block s hs
  unstable_contraction := ContractsField.block sᶜ hu

end Hyperbolic

end SmoothDynamics.RankOne
