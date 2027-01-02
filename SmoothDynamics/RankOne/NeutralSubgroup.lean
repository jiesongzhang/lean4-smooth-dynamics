/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Stabilizer
public import SmoothDynamics.RankOne.RelativeRigidity
public import SmoothDynamics.RankOne.MarkedWall
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A neutral model from the subgroup and the linear action

The model quotient kills exponentials of the displacement ideal. The
return therefore acts trivially on the quotient. Its covariance on the
vertical subgroup comes from the linearized action of the chosen element.
The group formulas use the exponential identities modulo ideals.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

open RightTranslations

variable {κ Γ L G D : Type*} [CommGroup Γ] [LieRing L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [Group G] [TopologicalSpace G] [Group D]
  {ρ : Γ →* Module.End ℝ L} {K : κ → Subgroup Γ} {m : κ → ℕ}
  {B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)}
  {A : WallModel ρ K B} {k : κ} {C : Subgroup G} {q : G →* D}

/-- A neutral subgroup with a given ambient exponential and a quotient
annihilating the displacement ideal of the wall. -/
structure NeutralSubgroup (A : WallModel ρ K B) (k : κ) (C : Subgroup G)
    (q : G →* D) where
  exp : L ≃ₜ G
  laws : ExponentialLaws (⇑exp)
  product : ProductCongruence (⇑exp)
  action : G →* G
  intertwines : ∀ v, action (exp v) = exp (ρ (A.b k) v)
  stable : ∀ c ∈ C, action c ∈ C
  vertical : ∀ v, exp (A.vertical k v) ∈ C
  kernel : ∀ v ∈ displacementIdeal ρ (K k), q (exp v) = 1

namespace NeutralSubgroup

variable (N : NeutralSubgroup A k C q)

/-- The entire ambient return, hence also the neutral return, induces
the identity on the quotient. -/
theorem quotient_action (g : G) : q (N.action g) = q g := by
  obtain ⟨v, rfl⟩ := N.exp.surjective g
  have h := sub_mem_displacementIdeal (ρ := ρ) (A.mem k) v
  obtain ⟨w, hw, he⟩ := N.laws.add _ v _ h
  rw [add_sub_cancel] at he
  rw [N.intertwines, he, map_mul, N.kernel w hw, mul_one]

/-- Exponentials on one line multiply by adding parameters. -/
theorem exp_line (v : L) (t s : ℝ) :
    N.exp ((t + s) • v) = N.exp (t • v) * N.exp (s • v) := by
  have h : ⁅t • v, s • v⁆ ∈ (⊥ : LieIdeal ℝ L) := by
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    exact LieSubmodule.zero_mem _
  obtain ⟨w, hw, he⟩ := N.product _ _ _ h
  rw [LieSubmodule.mem_bot] at hw
  rw [hw, add_zero] at he
  rw [add_smul, he]

variable [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L]

theorem action_continuous : Continuous N.action := by
  have he : (⇑N.action) = N.exp ∘ (ρ (A.b k)) ∘ N.exp.symm := by
    funext g
    rw [comp_apply, comp_apply, ← N.intertwines, Homeomorph.apply_symm_apply]
  rw [he]
  exact N.exp.continuous.comp
    ((ρ (A.b k)).continuous_of_finiteDimensional.comp N.exp.symm.continuous)

/-- The common marked model with the very same vertical linear action
as in the algebraic criterion. No fixed-space assumption is needed. -/
def model : NeutralModel C D (WallSpace (m k)) where
  map := (N.action.comp C.subtype).codRestrict C (fun c ↦ N.stable c c.property)
  quotient := q.comp C.subtype
  exp := fun v ↦ ⟨N.exp (A.vertical k v), N.vertical v⟩
  linear := B k
  map_cont := (N.action_continuous.comp continuous_subtype_val).subtype_mk _
  exp_cont := ((N.exp.continuous.comp
    (A.vertical k).continuous_of_finiteDimensional).subtype_mk _).continuousAt
  exp_zero := Subtype.ext (by
    change N.exp (A.vertical k 0) = 1
    rw [map_zero, N.laws.zero])
  exp_free := Eventually.of_forall fun v hv ↦ by
    have he : N.exp (A.vertical k v) = 1 := congrArg Subtype.val hv
    apply A.injective k
    rw [map_zero]
    exact N.exp.injective (he.trans N.laws.zero.symm)
  line := fun v t s ↦ Subtype.ext (by
    change N.exp (A.vertical k ((t + s) • v)) =
      N.exp (A.vertical k (t • v)) * N.exp (A.vertical k (s • v))
    simp only [map_smul, N.exp_line])
  vertical := fun v ↦ N.kernel _ (A.image k v)
  trivial := fun c ↦ N.quotient_action c
  covariance := fun v ↦ Subtype.ext (by
    change N.action (N.exp (A.vertical k v)) = N.exp (A.vertical k (B k v))
    rw [N.intertwines, A.intertwines])

/-- Fixed model parameters are precisely exponentials of common fixed
vectors. This is where the algebraic intersection condition enters. -/
theorem fixed_iff (h : Disjoint (displacementIdeal ρ (K k)).toSubmodule
      (subactionFixedSpace ρ (K k))) (c : C) :
    N.model.map c = c ↔ N.exp.symm c ∈ subactionFixedSpace ρ (K k) := by
  have he : N.action c = N.exp (ρ (A.b k) (N.exp.symm c)) := by
    rw [← N.intertwines, Homeomorph.apply_symm_apply]
  constructor
  · intro hc
    have hg : N.action c = c := congrArg Subtype.val hc
    have ht : ρ (A.b k) (N.exp.symm c) = N.exp.symm c := by
      apply N.exp.injective
      rw [← he, hg, Homeomorph.apply_symm_apply]
    rw [← (fitting_eq_of_vertical_disjoint (A.mem k) (A.generic k) h).2]
    exact mem_fittingKernel_of_fixed ht
  · intro hc
    apply Subtype.ext
    change N.action c = c
    rw [he, hc (A.b k) (A.mem k), Homeomorph.apply_symm_apply]

end NeutralSubgroup

end SmoothDynamics.RankOne
