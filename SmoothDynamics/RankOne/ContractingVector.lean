/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Converse
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Positivity

/-!
# Contracting vectors from the complex spectrum

A complex eigenvalue strictly inside the unit disk gives a real vector
with an exponential estimate. We apply a real component map to its
eigenvector. This avoids putting a norm on a tensor product and does not
involve generalized eigenvectors. Every nonzero finite-dimensional
hyperbolic automorphism has such a vector in at least one time direction.
-/

@[expose] public section

open Function
open scoped TensorProduct

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Module.End ℝ E} {μ : ℂ}

/-- Absence of complex eigenvalues of modulus one. -/
def OffUnitCircle (B : Module.End ℝ E) : Prop :=
  ∀ ⦃μ : ℂ⦄, Module.End.HasEigenvalue (B.baseChange ℂ) μ → ‖μ‖ ≠ 1

/-- Existence of a nonzero vector contracting at an exponential rate. -/
def HasContractingVector (B : E → E) : Prop :=
  ∃ x : E, x ≠ 0 ∧ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧
    ∀ n : ℕ, ‖B^[n] x‖ ≤ C * δ ^ n

theorem inverse_eigenvalue (h : A * B = 1)
    (hμ : Module.End.HasEigenvalue (B.baseChange ℂ) μ) :
    μ ≠ 0 ∧ Module.End.HasEigenvalue (A.baseChange ℂ) μ⁻¹ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have he : μ • A.baseChange ℂ v = v := by
    rw [← map_smul, ← hv.apply_eq_smul, ← mul_apply_eq_comp, ← LinearMap.baseChange_mul,
      h, LinearMap.baseChange_one, one_apply_eq_self]
  have hn : μ ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at he
    exact hv.2 he.symm
  refine ⟨hn, Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv.2⟩⟩
  rw [Module.End.mem_eigenspace_iff]
  exact (inv_smul_smul₀ hn _).symm.trans (congrArg (μ⁻¹ • ·) he)

theorem OffUnitCircle.inverse (hb : OffUnitCircle B) (h : B * A = 1) :
    OffUnitCircle A := by
  intro μ hμ he
  apply hb (inverse_eigenvalue h hμ).2
  rw [norm_inv, he, inv_one]

/-- A real component of a contracting complex eigenvector supplies the
required nonzero real vector. -/
theorem contracting_of_eigenvalue (hμ : Module.End.HasEigenvalue (B.baseChange ℂ) μ)
    (hp : 0 < ‖μ‖) (hlt : ‖μ‖ < 1) : HasContractingVector B := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨l, hl⟩ : ∃ l : ℂ →ₗ[ℝ] ℝ, component l v ≠ 0 := by
    by_contra! h
    have he := component_reconstruction v
    rw [h Complex.reLm, h Complex.imLm, TensorProduct.tmul_zero, TensorProduct.tmul_zero,
      zero_add] at he
    exact hv.2 he.symm
  let L : ℂ →L[ℝ] E := LinearMap.toContinuousLinearMap
    ((component l).comp ((LinearMap.toSpanSingleton ℂ (ℂ ⊗[ℝ] E) v).restrictScalars ℝ))
  have h1 : L 1 = component l v := by
    change component l ((1 : ℂ) • v) = _
    rw [one_smul]
  have hL (z : ℂ) : B (L z) = L (μ * z) := by
    change B (component l (z • v)) = component l ((μ * z) • v)
    rw [← component_baseChange, (B.baseChange ℂ).map_smul z v, hv.apply_eq_smul,
      smul_smul, mul_comm μ z]
  have hpow (n : ℕ) : B^[n] (component l v) = L (μ ^ n) := by
    induction n with
    | zero => rw [iterate_zero_apply, pow_zero, h1]
    | succ n ih => rw [iterate_succ_apply', ih, hL, pow_succ']
  have hpos : 0 < ‖L‖ := by
    have h := L.le_opNorm 1
    rw [h1, norm_one, mul_one] at h
    exact (norm_pos_iff.mpr hl).trans_le h
  refine ⟨_, hl, ‖L‖, ‖μ‖, hpos, hp, hlt, fun n => ?_⟩
  rw [hpow, ← norm_pow]
  exact L.le_opNorm _

variable [FiniteDimensional ℝ E] [Nontrivial E]

private theorem exists_complex_eigenvalue (B : Module.End ℝ E) :
    ∃ μ : ℂ, Module.End.HasEigenvalue (B.baseChange ℂ) μ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hne : (1 : ℂ) ⊗ₜ[ℝ] x ≠ 0 := by
    intro h
    apply hx
    simpa only [component_tmul, show Complex.reLm 1 = 1 from rfl, one_smul, map_zero] using
      congrArg (component (E := E) Complex.reLm) h
  let _ : Nontrivial (ℂ ⊗[ℝ] E) := ⟨_, _, hne⟩
  exact Module.End.exists_eigenvalue (B.baseChange ℂ)

/-- Choose a time direction on a nonzero hyperbolic space. -/
theorem contracting_or_inverse (h : A * B = 1) (hb : OffUnitCircle B) :
    HasContractingVector B ∨ HasContractingVector A := by
  obtain ⟨μ, hμ⟩ := exists_complex_eigenvalue B
  obtain ⟨hn, hi⟩ := inverse_eigenvalue h hμ
  have hp := norm_pos_iff.mpr hn
  rcases lt_or_gt_of_ne (hb hμ) with hl | hl
  · exact Or.inl (contracting_of_eigenvalue hμ hp hl)
  · exact Or.inr (contracting_of_eigenvalue hi (norm_pos_iff.mpr (inv_ne_zero hn))
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hl))

private theorem product_lower (s : Multiset ℂ) (h : ∀ z ∈ s, 1 < ‖z‖) :
    1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h z (Multiset.mem_cons_self _ _)).le
      (ih fun w hw => h w (Multiset.mem_cons_of_mem hw))

/-- A hyperbolic automorphism with determinant of absolute value at most
one contracts a nonzero vector in forward time. -/
theorem contracting_of_det_le_one (h : A * B = 1) (hb : OffUnitCircle B)
    (hd : ‖LinearMap.det B‖ ≤ 1) : HasContractingVector B := by
  let T : Module.End ℂ (ℂ ⊗[ℝ] E) := B.baseChange ℂ
  have hdet : ‖LinearMap.det T‖ ≤ 1 := by
    rw [show T = B.baseChange ℂ from rfl, LinearMap.det_baseChange]
    exact (Complex.norm_real _).trans_le hd
  have hroot (μ : ℂ) : μ ∈ T.charpoly.roots ↔ T.HasEigenvalue μ := by
    rw [Polynomial.mem_roots T.charpoly_monic.ne_zero, Module.End.hasEigenvalue_iff_isRoot_charpoly]
  by_contra hn
  have hgt (μ : ℂ) (hm : μ ∈ T.charpoly.roots) : 1 < ‖μ‖ := by
    have he := (hroot μ).mp hm
    rcases lt_or_gt_of_ne (hb he) with hlt | hlt
    · exact (hn (contracting_of_eigenvalue he (norm_pos_iff.mpr (inverse_eigenvalue h he).1)
        hlt)).elim
    · exact hlt
  obtain ⟨μ, hm⟩ := exists_complex_eigenvalue B
  have hμ := (hroot μ).mpr hm
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hμ
  have hs' : 1 ≤ ‖s.prod‖ := product_lower s fun z hz => hgt z (by
    rw [hs]
    exact Multiset.mem_cons_of_mem hz)
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits T.charpoly), hs,
    Multiset.prod_cons, norm_mul] at hdet
  exact (hgt μ hμ).not_ge ((le_mul_of_one_le_right (norm_nonneg μ) hs').trans hdet)

end SmoothDynamics.RankOne
