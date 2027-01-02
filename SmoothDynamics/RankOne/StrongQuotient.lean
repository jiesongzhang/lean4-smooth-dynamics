/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HomogeneousAtlas
public import SmoothDynamics.RankOne.HomogeneousBoxes
public import SmoothDynamics.RankOne.LogProduct

/-!
# The strong quotient criterion in a marked homogeneous space

Assume the neutral subgroup and the kernel ideal span in logarithmic
coordinates. Local translation and comparison estimates on neutral
plaques suffice for a smooth structure making the projection a
submersion. The proof constructs the product coordinates, local slice,
quotient charts and the ambient submersion. In the maximal case it also
produces the unique smooth quotient action.
-/

@[expose] public section

open Function Manifold Set
open scoped ContDiff

namespace SmoothDynamics.RankOne.HomogeneousSpace

variable {E H M Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [CommGroup Γ]
    {I : ModelWithCorners ℝ E H} {α : Γ →* Equiv.Perm M}
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L]
    (e : L ≃ₜ G) (D : RightTranslations.ExponentialLaws e)
    (P : RightTranslations.ProductCongruence e) (Λ : Subgroup G) [DiscreteTopology Λ]
    (c : G ⧸ Λ ≃ₜ M) {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (u : V ≃L[ℝ] L) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] {C : Subgroup G} {T : Submodule ℝ V}

/-- The normalized product chart and the intersection coordinates are
automatic from the span condition. -/
theorem boxes_of_estimates (hm : SmoothLogProduct (exponentialChart e u))
    (J : LieIdeal ℝ L) (hC : ∀ v, exponentialChart e u v ∈ C ↔ v ∈ T)
    (hspan : linearKernel u J ⊔ T = ⊤)
    (h : NeutralEstimates I (markedTranslations Λ c) (subgroupOfIdeal e D P J) C
      (projection Λ e D P J ∘ c.symm) B) :
    ∃ A : Submodule ℝ V, HasNeutralBoxes I (markedTranslations Λ c) (subgroupOfIdeal e D P J)
      (projection Λ e D P J ∘ c.symm) C A B (NeutralDirections (linearKernel u J) T) := by
  have h₀ : exponentialChart e u 0 = 1 := (congrArg e (map_zero u)).trans D.zero
  have hi (v : V) : exponentialChart e u (-v) = (exponentialChart e u v)⁻¹ :=
    (congrArg e (map_neg u v)).trans (D.inv _)
  exact h.boxes (marked_orbit_local Λ c) (exponentialChart e u) h₀ hi hm (exponential_line e u P)
    (exponential_mem_ideal e u D P J) hC hspan

variable [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L]

/-- The projection conclusion of the strong quotient proposition under
the local plaque estimates. The lattice saturation is assumed closed. -/
theorem smooth_strong_of_estimates (hm : SmoothLogProduct (exponentialChart e u))
    (J : LieIdeal ℝ L) (hclosed : IsClosed ((subgroupOfIdeal e D P J ⊔ Λ : Subgroup G) : Set G))
    (hC : ∀ v, exponentialChart e u v ∈ C ↔ v ∈ T) (hspan : linearKernel u J ⊔ T = ⊤)
    (h : NeutralEstimates I (markedTranslations Λ c) (subgroupOfIdeal e D P J) C
      (projection Λ e D P J ∘ c.symm) B) :
    let Z := TransverseModel B (NeutralDirections (linearKernel u J) T)
    let Y := G ⧸ (subgroupOfIdeal e D P J ⊔ Λ)
    ∃ _ : ChartedSpace Z Y, IsManifold 𝓘(ℝ, Z) ∞ Y ∧
      IsSubmersion I 𝓘(ℝ, Z) ∞ (projection Λ e D P J ∘ c.symm) := by
  obtain ⟨A, hb⟩ := boxes_of_estimates e D P Λ c u hm J hC hspan h
  have : T2Space G := e.symm.isEmbedding.t2Space
  exact smooth_strong_quotient e D P Λ c J hclosed hb

variable [CompactSpace (G ⧸ Λ)] [LieModule.IsNilpotent L L] [Group.FG Γ]

/-- A single finite-index restriction handles all subgroups. The maximal
factor is supplied unconditionally under the marking and algebraic
hypotheses. Its smooth presentation additionally uses a spanning neutral
subgroup with the local plaque estimates. In class at most two the group
law hypothesis follows from `smoothLogProduct_twoStep`. -/
theorem exists_power_smooth_of_estimates (hm : SmoothLogProduct (exponentialChart e u))
    (ρ : Γ →* Module.End ℝ L) (U : Γ →* MulAut G)
    (hU : ∀ g x, U g x ∈ Λ ↔ x ∈ Λ) (he : ∀ g v, e (ρ g v) = U g (e v))
    (hc : ∀ t, Semiconj c (action Λ U hU t) (α t)) (ha : ∀ t, ContMDiff I I ∞ (α t)) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ K ≤ (powMonoidHom (α := Γ) m).range,
        let J := displacementIdeal ρ K
        let q := projection Λ e D P J ∘ c.symm
        IsMaximalFactor α K q ∧
        ∀ {C : Subgroup G} {T : Submodule ℝ V} {B : Type} [NormedAddCommGroup B]
          [NormedSpace ℝ B] [FiniteDimensional ℝ B],
          (∀ v, exponentialChart e u v ∈ C ↔ v ∈ T) → linearKernel u J ⊔ T = ⊤ →
          NeutralEstimates I (markedTranslations Λ c) (subgroupOfIdeal e D P J) C q B →
            SmoothQuotientBase I α K q
              (TransverseModel B (NeutralDirections (linearKernel u J) T)) := by
  obtain ⟨m, hm', hi, h⟩ := exists_power_smooth_quotient e D P Λ c ρ U hU he hc ha
  refine ⟨m, hm', hi, ?_⟩
  intro K hK
  obtain ⟨hq, hf⟩ := h K hK
  refine ⟨hq, ?_⟩
  intro C T B _ _ _ hC hspan hg
  obtain ⟨A, hb⟩ := boxes_of_estimates e D P Λ c u hm (displacementIdeal ρ K) hC hspan hg
  have : T2Space G := e.symm.isEmbedding.t2Space
  exact hf hb

end SmoothDynamics.RankOne.HomogeneousSpace
