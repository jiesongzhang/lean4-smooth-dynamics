/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Spectral splitting at a modulus threshold

The sum of the full generalized eigenspaces for a set of eigenvalues is
preserved by every commuting operator. Cutting by an open inequality on
the modulus assigns the entire generalized eigenspace on the boundary to
the other summand. No norm on the vector space is needed.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- All generalized eigenspaces with eigenvalue in `s`, taken together. -/
noncomputable def spectralPart (T : Module.End ℂ W) (s : Set ℂ) : Submodule ℂ W :=
  ⨆ z ∈ s, T.maxGenEigenspace z

theorem maxGenEigenspace_le_spectralPart (T : Module.End ℂ W) {s : Set ℂ} {z : ℂ}
    (hz : z ∈ s) : T.maxGenEigenspace z ≤ spectralPart T s :=
  le_biSup T.maxGenEigenspace hz

/-- This also applies to each member of a commuting family. -/
theorem spectralPart_preserved {T S : Module.End ℂ W} (h : Commute T S) (s : Set ℂ) :
    ∀ x ∈ spectralPart T s, S x ∈ spectralPart T s := by
  have hle : spectralPart T s ≤ (spectralPart T s).comap S := by
    change (⨆ z ∈ s, T.maxGenEigenspace z) ≤ (spectralPart T s).comap S
    refine iSup₂_le fun z hz => ?_
    intro x hx
    have hs : S x ∈ T.maxGenEigenspace z :=
      Module.End.mapsTo_maxGenEigenspace_of_comm h z hx
    exact maxGenEigenspace_le_spectralPart T hz hs
  exact fun _ hx => hle hx

/-- A nonzero eigenvector belongs to a spectral summand precisely when
its eigenvalue belongs to the indexing set. -/
theorem mem_spectralPart_iff {T : Module.End ℂ W} {x : W} {z : ℂ} (s : Set ℂ)
    (hx : x ≠ 0) (he : T x = z • x) : x ∈ spectralPart T s ↔ z ∈ s := by
  have hz : x ∈ T.maxGenEigenspace z :=
    Module.End.eigenspace_le_maxGenEigenspace (f := T) (μ := z)
      (Module.End.mem_eigenspace_iff.mpr he)
  refine ⟨?_, fun hs => maxGenEigenspace_le_spectralPart T hs hz⟩
  intro hs
  by_contra hout
  have hd : Disjoint (T.maxGenEigenspace z) (spectralPart T s) :=
    T.independent_maxGenEigenspace.disjoint_biSup hout
  exact hx (Submodule.disjoint_def.mp hd x hz hs)

variable [FiniteDimensional ℂ W]

/-- Generalized eigenspaces for complementary subsets give complementary
subspaces, including when one of the subsets misses the spectrum. -/
theorem spectralPart_isCompl (T : Module.End ℂ W) (s : Set ℂ) :
    IsCompl (spectralPart T s) (spectralPart T sᶜ) := by
  have hd : Disjoint s sᶜ := by
    apply Set.disjoint_left.mpr
    intro z hs hc
    exact hc hs
  refine ⟨T.independent_maxGenEigenspace.disjoint_biSup_biSup hd, codisjoint_iff_le_sup.mpr ?_⟩
  rw [← T.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun z => ?_
  by_cases hz : z ∈ s
  · exact (maxGenEigenspace_le_spectralPart T hz).trans le_sup_left
  · have hc : z ∈ sᶜ := hz
    exact (maxGenEigenspace_le_spectralPart T hc).trans le_sup_right

/-- An invariant direct sum at a radial cut, with equality on the second
side. The assertion holds at every real threshold. -/
theorem exists_cut_spaces (T : Module.End ℂ W) (r : ℝ) :
    ∃ U V : Submodule ℂ W, IsCompl U V ∧ (∀ x ∈ U, T x ∈ U) ∧ (∀ x ∈ V, T x ∈ V) ∧
      (∀ z : ℂ, ∀ x ∈ U, x ≠ 0 → T x = z • x → r < ‖z‖) ∧
      (∀ z : ℂ, ∀ x ∈ V, x ≠ 0 → T x = z • x → ‖z‖ ≤ r) := by
  let s := {z : ℂ | r < ‖z‖}
  have hT : Commute T T := Commute.refl T
  refine ⟨spectralPart T s, spectralPart T sᶜ, spectralPart_isCompl T s,
    spectralPart_preserved hT s, spectralPart_preserved hT sᶜ, ?_, ?_⟩
  · intro z x hx hne he
    exact (mem_spectralPart_iff s hne he).mp hx
  · intro z x hx hne he
    have hz : z ∉ s := (mem_spectralPart_iff sᶜ hne he).mp hx
    exact le_of_not_gt hz

end SmoothDynamics.RankOne
