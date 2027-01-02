/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Directions
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Choose

/-!
# Simultaneous generalized eigenspaces inside an invariant subspace

Intersect with the primary spaces of one generator at a time. Every
nonzero intersection contains a common eigenline for the whole abelian
group, even if the chosen finite set does not generate the group.
-/

@[expose] public section

namespace SmoothDynamics.RankOne.Coarse

variable {K E Γ ι : Type*} [Field K] [IsAlgClosed K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [CommGroup Γ]
    (ρ : Γ →* Module.End K E) (g : ι → Γ) (V : Submodule K E)
    (hV : ∀ a, ∀ x ∈ V, ρ a x ∈ V)

omit [IsAlgClosed K] [FiniteDimensional K E] in
private theorem rho_commutes (a b : Γ) : Commute (ρ a) (ρ b) := by
  change ρ a * ρ b = ρ b * ρ a
  rw [← map_mul, ← map_mul, mul_comm]

include hV in
private theorem primary_induction (s : Finset ι) (Y : Submodule K E)
    (h : ∀ x ∈ V, (∀ i ∈ s, ∃ μ : K, x ∈ (ρ (g i)).maxGenEigenspace μ) → x ∈ Y) :
    V ≤ Y := by
  classical
  induction s using Finset.induction_on generalizing V with
  | empty => exact fun x hx ↦ h x hx fun i hi ↦ (Finset.notMem_empty i hi).elim
  | @insert i s _his ih =>
    have hd : V = ⨆ μ, V ⊓ (ρ (g i)).maxGenEigenspace μ :=
      Submodule.eq_iSup_inf_genEigenspace ⊤ (hV (g i))
        (ρ (g i)).iSup_maxGenEigenspace_eq_top
    refine hd.le.trans (iSup_le fun μ ↦ ?_)
    have hi (a : Γ) (x : E) (hx : x ∈ V ⊓ (ρ (g i)).maxGenEigenspace μ) :
        ρ a x ∈ V ⊓ (ρ (g i)).maxGenEigenspace μ :=
      ⟨hV a x hx.1, Module.End.mapsTo_maxGenEigenspace_of_comm
        (rho_commutes ρ (g i) a) μ hx.2⟩
    refine ih _ hi fun x hx he ↦ h x hx.1 ?_
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨μ, hx.2⟩
    · exact he j hj

include hV in
/-- A joint generalized eigenvector in an invariant subspace gives an
ordinary character in that subspace with the prescribed values. -/
theorem exists_character_of_primary {x : E} (hx : x ∈ V) (hzero : x ≠ 0)
    (μ : ι → K) (hμ : ∀ i, x ∈ (ρ (g i)).maxGenEigenspace (μ i)) :
    ∃ χ ∈ charactersIn ρ V, ∀ i, χ (g i) = μ i := by
  let S := V ⊓ ⨅ i, (ρ (g i)).maxGenEigenspace (μ i)
  have hn : S ≠ ⊥ := by
    have hs : x ∈ S := ⟨hx, (Submodule.mem_iInf _).mpr hμ⟩
    intro hbot
    rw [hbot] at hs
    exact hzero ((Submodule.mem_bot K).mp hs)
  have hi (a : Γ) (y : E) (hy : y ∈ S) : ρ a y ∈ S :=
    ⟨hV a y hy.1, (Submodule.mem_iInf _).mpr fun i ↦
      Module.End.mapsTo_maxGenEigenspace_of_comm (rho_commutes ρ (g i) a) (μ i)
        ((Submodule.mem_iInf _).mp hy.2 i)⟩
  obtain ⟨χ, y, hy, hy₀, hχ⟩ := exists_character_in_submodule ρ hn hi
  refine ⟨χ, ⟨y, hy.1, hy₀, hχ⟩, fun i ↦ ?_⟩
  by_contra hne
  apply hy₀
  rw [← Submodule.mem_bot (R := K), ← ((ρ (g i)).disjoint_genEigenspace hne 1 ⊤).eq_bot]
  exact ⟨Module.End.mem_eigenspace_iff.mpr (hχ _), (Submodule.mem_iInf _).mp hy.2 i⟩

include hV in
/-- To test a subspace inclusion, it suffices to check the joint primary
vectors associated with characters that occur on the source subspace. -/
theorem joint_primary_induction [Finite ι] (Y : Submodule K E)
    (h : ∀ χ ∈ charactersIn ρ V, ∀ x ∈ V,
      (∀ i, x ∈ (ρ (g i)).maxGenEigenspace (χ (g i))) → x ∈ Y) :
    V ≤ Y := by
  classical
  letI := Fintype.ofFinite ι
  refine primary_induction ρ g V hV Finset.univ Y fun x hx he ↦ ?_
  by_cases hzero : x = 0
  · rw [hzero]
    exact Y.zero_mem
  choose μ hμ using fun i ↦ he i (Finset.mem_univ i)
  obtain ⟨χ, hχ, heq⟩ := exists_character_of_primary ρ g V hV hx hzero μ hμ
  refine h χ hχ x hx fun i ↦ ?_
  rw [heq]
  exact hμ i

end SmoothDynamics.RankOne.Coarse
