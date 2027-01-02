/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Checks
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Homeomorph.Defs

/-!
# The normal subgroup obtained by exponentiating an ideal

The exponential identities modulo ideals imply normality and identify
the fibers of the quotient in logarithmic coordinates. No analytic
convergence statement about the Campbell–Hausdorff series is needed.
-/

@[expose] public section

namespace SmoothDynamics.RankOne.RightTranslations

variable {L G : Type*} [LieRing L] [LieAlgebra ℝ L] [Group G]
  [TopologicalSpace L] [TopologicalSpace G]
  (e : L ≃ₜ G) (D : ExponentialLaws (⇑e)) (P : ProductCongruence (⇑e))
  (I : LieIdeal ℝ L)

/-- The image of the ideal under the exponential. -/
def expIdeal : Subgroup G := HomogeneousSpace.subgroupOfIdeal e D P I

instance expIdeal_normal : (expIdeal e D P I).Normal :=
  HomogeneousSpace.subgroup_normal e D P I

theorem mem_expIdeal_iff (v : L) : e v ∈ expIdeal e D P I ↔ v ∈ I := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact e.injective he ▸ hw
  · exact fun hv ↦ ⟨v, hv, rfl⟩

/-- Quotient fibers are affine translates of the ideal in exponential
coordinates, even though the group need not be abelian. -/
theorem expIdeal_quotient_eq (x y : L) :
    QuotientGroup.mk' (expIdeal e D P I) (e x) =
      QuotientGroup.mk' (expIdeal e D P I) (e y) ↔ y - x ∈ I := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨v, hv, hp⟩ := P I x w (I.lie_mem hw)
    rw [he, mul_inv_cancel_left] at hp
    rw [e.injective hp, add_assoc, add_sub_cancel_left]
    exact I.toSubmodule.add_mem hw hv
  · intro h
    obtain ⟨w, hw, he⟩ := D.add I x (y - x) h
    rw [add_sub_cancel] at he
    exact ⟨w, hw, by rw [he, inv_mul_cancel_left]⟩

end SmoothDynamics.RankOne.RightTranslations
