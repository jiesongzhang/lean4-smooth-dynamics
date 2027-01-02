/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ExponentialIdeal
public import SmoothDynamics.RankOne.NeutralSubgroup
public import SmoothDynamics.RankOne.VerticalWallModel

/-!
# Neutral subgroups with the actual displacement quotient

The general construction uses the ambient automorphism and invariant
neutral subgroup. In nilpotency class at most two, both are constructed
from the linear action and the neutral Lie subalgebra.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

open RightTranslations

variable {κ Γ L G : Type*} [CommGroup Γ] [LieRing L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [Group G] [TopologicalSpace G]
  {ρ : Γ →* Module.End ℝ L} {K : κ → Subgroup Γ} {m : κ → ℕ}
  {B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)}
  {A : WallModel ρ K B} {k : κ} {C : Subgroup G}

variable (e : L ≃ₜ G)

/-- Use the normal subgroup obtained by exponentiating the displacement
ideal for the marked neutral model. -/
def NeutralSubgroup.of_displacement
    (D : ExponentialLaws (⇑e)) (P : ProductCongruence (⇑e))
    (g : G →* G) (hg : ∀ v, g (e v) = e (ρ (A.b k) v))
    (hs : ∀ c ∈ C, g c ∈ C) (hv : ∀ v, e (A.vertical k v) ∈ C) :
    NeutralSubgroup A k C
      (QuotientGroup.mk' (expIdeal e D P (displacementIdeal ρ (K k)))) where
  exp := e
  laws := D
  product := P
  action := g
  intertwines := hg
  stable := hs
  vertical := hv
  kernel := fun v h ↦ (QuotientGroup.eq_one_iff _).mpr ⟨v, h, rfl⟩

namespace RightTranslations.TwoStep

variable (T : TwoStep (⇑e)) (H : LieSubalgebra ℝ L)

/-- In class two the truncated product formula gives closure of the
exponential image of any Lie subalgebra. -/
def expSubalgebra : Subgroup G where
  carrier := {g | ∃ v ∈ H, e v = g}
  one_mem' := ⟨0, H.zero_mem, T.laws.zero⟩
  mul_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨_, H.toSubmodule.add_mem (H.toSubmodule.add_mem hv hw)
      (H.toSubmodule.smul_mem (2 : ℝ)⁻¹ (H.lie_mem hv hw)), (T.product v w).symm⟩
  inv_mem' := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-v, H.toSubmodule.neg_mem hv, T.laws.inv v⟩

/-- A bracket-preserving linear action acts by homomorphisms in
exponential coordinates. -/
def inducedMap (hρ : PreservesLieBracket ρ) (g : Γ) : G →* G where
  toFun c := e (ρ g (e.symm c))
  map_one' := by
    have hz : e.symm 1 = 0 := by rw [← T.laws.zero, Homeomorph.symm_apply_apply]
    rw [hz, map_zero, T.laws.zero]
  map_mul' := by
    intro c d
    obtain ⟨x, rfl⟩ := e.surjective c
    obtain ⟨y, rfl⟩ := e.surjective d
    rw [T.product, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply,
      map_add (ρ g), map_add (ρ g), map_smul (ρ g), hρ, T.product]

theorem inducedMap_exp (hρ : PreservesLieBracket ρ) (g : Γ) (v : L) :
    T.inducedMap e hρ g (e v) = e (ρ g v) := by
  change e (ρ g (e.symm (e v))) = _
  rw [Homeomorph.symm_apply_apply]

/-- A relative neutral model from the Lie subalgebra and the chosen
generic element, with no separate group covariance or quotient axioms. -/
def neutralSubgroup (hρ : PreservesLieBracket ρ)
    (hs : ∀ x ∈ H, ρ (A.b k) x ∈ H)
    (hv : ∀ v, A.vertical k v ∈ H) :
    NeutralSubgroup A k (T.expSubalgebra e H)
      (QuotientGroup.mk' (expIdeal e T.laws T.productCongruence
        (displacementIdeal ρ (K k)))) :=
  NeutralSubgroup.of_displacement e T.laws T.productCongruence
    (T.inducedMap e hρ (A.b k)) (T.inducedMap_exp e hρ (A.b k))
    (by
      rintro _ ⟨v, h, rfl⟩
      exact ⟨_, hs v h, (T.inducedMap_exp e hρ _ _).symm⟩)
    (fun v ↦ ⟨_, hv v, rfl⟩)

end RightTranslations.TwoStep

end SmoothDynamics.RankOne
