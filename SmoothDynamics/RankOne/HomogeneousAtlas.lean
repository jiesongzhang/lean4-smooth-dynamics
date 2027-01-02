/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.MarkedTranslations
public import SmoothDynamics.RankOne.NeutralAtlas
public import SmoothDynamics.RankOne.Perturbation

/-!
# From a homogeneous marking to smooth quotient structures

For a fixed ideal the topological projection is the actual map of coset
spaces, transported by a homeomorphism. For displacement ideals use the
finite-index maximal factor theorem. The one finite-index subgroup is
chosen before the neutral-box hypotheses for individual subactions.
-/

@[expose] public section

open Filter Function Manifold Module Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E H M Γ Y V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [CommGroup Γ]
    {I : ModelWithCorners ℝ E H} {α : Γ →* Equiv.Perm M}

/-- The smooth presentation of a quotient in a specified linear model,
including uniqueness of the descending action. -/
def SmoothQuotientBase (I : ModelWithCorners ℝ E H) (α : Γ →* Equiv.Perm M)
    (K : Subgroup Γ) [TopologicalSpace Y] (q : M → Y) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∃ _ : ChartedSpace V Y, IsManifold 𝓘(ℝ, V) ∞ Y ∧ IsSubmersion I 𝓘(ℝ, V) ∞ q ∧
    ∃! b : (Γ ⧸ K) →* (Y ≃ₜ Y), (∀ t : Γ, ∀ x, b t (q x) = q (α t x)) ∧
      ∀ t : Γ ⧸ K, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (b t)

namespace HomogeneousSpace

variable [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L] (e : L ≃ₜ G)
    (D : RightTranslations.ExponentialLaws e) (P : RightTranslations.ProductCongruence e)
    (Λ : Subgroup G) [DiscreteTopology Λ] (c : G ⧸ Λ ≃ₜ M)

omit [Group G] [IsTopologicalGroup G] in
private theorem group_topology (e : L ≃ₜ G) :
    T2Space G ∧ SecondCountableTopology G ∧ LocallyCompactSpace G := by
  let h := e.symm.trans (Module.finBasis ℝ L).equivFun.toContinuousLinearEquiv.toHomeomorph
  exact ⟨h.isEmbedding.t2Space, h.isInducing.secondCountableTopology,
    h.isOpenEmbedding.locallyCompactSpace⟩

variable {C A : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]
    [TopologicalSpace A] {B W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Smoothness of a given ideal quotient with closed lattice saturation,
without requiring maximality for a subaction. -/
theorem smooth_strong_quotient (J : LieIdeal ℝ L)
    (hclosed : IsClosed ((subgroupOfIdeal e D P J ⊔ Λ : Subgroup G) : Set G))
    (hbox : HasNeutralBoxes I (markedTranslations Λ c) (subgroupOfIdeal e D P J)
      (projection Λ e D P J ∘ c.symm) C A B W) :
    ∃ _ : ChartedSpace (TransverseModel B W) (G ⧸ (subgroupOfIdeal e D P J ⊔ Λ)),
      IsManifold 𝓘(ℝ, TransverseModel B W) ∞ (G ⧸ (subgroupOfIdeal e D P J ⊔ Λ)) ∧
        IsSubmersion I 𝓘(ℝ, TransverseModel B W) ∞ (projection Λ e D P J ∘ c.symm) := by
  obtain ⟨ht, hs, hl⟩ := group_topology e
  have : (subgroupOfIdeal e D P J).Normal := subgroup_normal e D P J
  have : T2Space (G ⧸ (subgroupOfIdeal e D P J ⊔ Λ)) := hausdorff _ hclosed
  exact hbox.smooth_quotient ((isQuotientMap_projection Λ e D P J).comp c.symm.isQuotientMap)
    (isClosed_subgroupOfIdeal e D P J) (continuous_markedTranslations Λ c)
    (continuous_marked_orbit Λ c) (countable_marked_stabilizer Λ c)
    (marked_projection_fibers Λ c e D P J)

variable [CompactSpace (G ⧸ Λ)]

/-- A concrete maximal projection after marking acquires a smooth
structure from its neutral boxes. Hausdorffness of the base follows
from maximality. -/
theorem smooth_maximal_quotient (J : LieIdeal ℝ L) {K : Subgroup Γ}
    (Hq : IsMaximalFactor α K (projection Λ e D P J ∘ c.symm))
    (ha : ∀ t, ContMDiff I I ∞ (α t))
    (hbox : HasNeutralBoxes I (markedTranslations Λ c) (subgroupOfIdeal e D P J)
      (projection Λ e D P J ∘ c.symm) C A B W) :
    SmoothQuotientBase I α K (projection Λ e D P J ∘ c.symm) (TransverseModel B W) := by
  obtain ⟨ht, hs, hl⟩ := group_topology e
  have : CompactSpace M := c.surjective.compactSpace c.continuous
  have : T2Space (G ⧸ (subgroupOfIdeal e D P J ⊔ Λ)) := Hq.hausdorff
  have : (subgroupOfIdeal e D P J).Normal := subgroup_normal e D P J
  exact Hq.smooth_base_of_neutral_boxes ha (isClosed_subgroupOfIdeal e D P J)
    (continuous_markedTranslations Λ c) (continuous_marked_orbit Λ c)
    (countable_marked_stabilizer Λ c) (marked_projection_fibers Λ c e D P J) hbox

variable [LieModule.IsNilpotent L L] [Group.FG Γ]

/-- For one finite-index power subgroup, every subaction has the given
maximal factor. For each subaction admitting the geometric estimates of
a neutral box the factor is a smooth quotient. -/
theorem exists_power_smooth_quotient (ρ : Γ →* Module.End ℝ L) (U : Γ →* MulAut G)
    (hU : ∀ g x, U g x ∈ Λ ↔ x ∈ Λ) (he : ∀ g v, e (ρ g v) = U g (e v))
    (hc : ∀ t, Semiconj c (action Λ U hU t) (α t)) (ha : ∀ t, ContMDiff I I ∞ (α t)) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ K ≤ (powMonoidHom (α := Γ) m).range,
        let J := displacementIdeal ρ K
        let q := projection Λ e D P J ∘ c.symm
        IsMaximalFactor α K q ∧
        ∀ {C A : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]
          [TopologicalSpace A] {B W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
          [FiniteDimensional ℝ B] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
          HasNeutralBoxes I (markedTranslations Λ c) (subgroupOfIdeal e D P J) q C A B W →
            SmoothQuotientBase I α K q (TransverseModel B W) := by
  have : T2Space G := (group_topology e).1
  obtain ⟨m, hm, hi, hp⟩ := exists_power_factor e D P Λ ρ U hU he
    Subgroup.isClosed_of_discreteTopology
  refine ⟨m, hm, hi, ?_⟩
  intro K hK
  have h := (hp K hK).transport c hc
  refine ⟨h, ?_⟩
  intro C A _ _ _ _ _ B W _ _ _ _ _ _ hbox
  exact smooth_maximal_quotient e D P Λ c (displacementIdeal ρ K) h ha hbox

end HomogeneousSpace

end SmoothDynamics.RankOne
