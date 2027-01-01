/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.QuotientAction
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fixed vectors in the displacement ideal

The Fitting test of Lemma 4.1(ii) in *Rank-one factors and global rigidity of
Anosov actions*. We use the actual kernel and image of the dimension-th power
of the displacement of a chosen element. We require that every element of the
subgroup act unipotently on that kernel. We impose no bound on the exponents,
no simultaneous choice of a basis and no semisimplicity.

The main outputs are the criterion, equality of the three vertical subspaces
and invertibility of the chosen displacement on the vertical ideal.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

section FixedVectors

variable {k Γ V : Type*} [Field k] [CommGroup Γ] [AddCommGroup V] [Module k V]

/-- Common fixed vectors of the subgroup. -/
def subactionFixedSpace (ρ : Γ →* Module.End k V) (K : Subgroup Γ) : Submodule k V where
  carrier := {x | ∀ g ∈ K, ρ g x = x}
  zero_mem' := fun g _ => map_zero (ρ g)
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add, hx g hg, hy g hg]
  smul_mem' := by
    intro a x hx g hg
    rw [map_smul, hx g hg]

/-- Unipotence of the subaction on a specified space, in pointwise form. -/
def UnipotentOn (ρ : Γ →* Module.End k V) (K : Subgroup Γ) (W : Submodule k V) : Prop :=
  ∀ g ∈ K, ∀ x ∈ W, ∃ n : ℕ, ((ρ g - 1) ^ n) x = 0

private theorem fixed_of_power_zero (T : Module.End k V) (W : Submodule k V)
    (hW : ∀ x ∈ W, T x ∈ W) (n : ℕ) (x : V) (hx : x ∈ W) (hne : x ≠ 0)
    (hpow : ((T - 1) ^ n) x = 0) : ∃ y ∈ W, y ≠ 0 ∧ T y = y := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hpow
    exact (hne hpow).elim
  | succ n ih =>
    by_cases h : T x = x
    · exact ⟨x, hx, hne, h⟩
    · rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self] at hpow
      exact ih _ (W.sub_mem (hW x hx) hx) (sub_ne_zero.mpr h) hpow

/-- A nonzero invariant subspace on which commuting operators act unipotently
contains a nonzero common fixed vector. Choose a minimal such subspace by
dimension and intersect it with the fixed space of each individual operator. -/
theorem exists_fixed_of_unipotentOn [FiniteDimensional k V] {ρ : Γ →* Module.End k V}
    {K : Subgroup Γ} {W : Submodule k V} (hne : W ≠ ⊥)
    (hW : ∀ g ∈ K, ∀ x ∈ W, ρ g x ∈ W) (hu : UnipotentOn ρ K W) :
    ∃ x ∈ W, x ≠ 0 ∧ x ∈ subactionFixedSpace ρ K := by
  classical
  let P (n : ℕ) : Prop := ∃ U : Submodule k V, U ≤ W ∧ U ≠ ⊥ ∧
    (∀ g ∈ K, ∀ x ∈ U, ρ g x ∈ U) ∧ Module.finrank k U = n
  have hex : ∃ n, P n := ⟨_, W, le_rfl, hne, hW, rfl⟩
  obtain ⟨U, hUW, hU, hs, hdim⟩ := Nat.find_spec hex
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  refine ⟨x, hUW hx, hx0, ?_⟩
  intro g hg
  let A := U ⊓ LinearMap.ker (ρ g - 1)
  have hA : A ≠ ⊥ := by
    obtain ⟨n, hn⟩ := hu g hg x (hUW hx)
    obtain ⟨y, hy, hy0, hgy⟩ := fixed_of_power_zero (ρ g) U (hs g hg) n x hx hx0 hn
    have hyA : y ∈ A := by
      refine ⟨hy, ?_⟩
      change (ρ g - 1) y = 0
      rw [LinearMap.sub_apply, one_apply_eq_self, hgy, sub_self]
    intro he
    rw [he] at hyA
    exact hy0 ((Submodule.mem_bot k).mp hyA)
  have ha (t : Γ) (ht : t ∈ K) (y : V) (hy : y ∈ A) : ρ t y ∈ A := by
    refine ⟨hs t ht y hy.1, ?_⟩
    have hgy : ρ g y = y := by
      have h : (ρ g - 1) y = 0 := hy.2
      rwa [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at h
    change (ρ g - 1) (ρ t y) = 0
    rw [LinearMap.sub_apply, one_apply_eq_self,
      commuting_apply ρ g t, hgy, sub_self]
  have hle : U ≤ A := by
    by_contra hn
    have hlt : A < U := lt_of_le_not_ge inf_le_left hn
    have hd := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hdim] at hd
    exact Nat.find_min hex hd ⟨A, hlt.le.trans hUW, hA, ha, rfl⟩
  have h : (ρ g - 1) x = 0 := (hle hx).2
  rwa [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at h

end FixedVectors

section FittingDecomposition

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The generalized one-space T of the chosen map B. -/
noncomputable def fittingKernel (B : Module.End k V) : Submodule k V :=
  LinearMap.ker ((B - 1) ^ Module.finrank k V)

/-- The complementary Fitting summand U. -/
noncomputable def fittingImage (B : Module.End k V) : Submodule k V :=
  LinearMap.range ((B - 1) ^ Module.finrank k V)

variable [FiniteDimensional k V]

/-- The Fitting sum U ⊕ T at the eigenvalue one. -/
theorem fitting_isCompl (B : Module.End k V) : IsCompl (fittingImage B) (fittingKernel B) := by
  let D := (B - 1) ^ Module.finrank k V
  have hdim := (LinearMap.finrank_range_add_finrank_ker D).symm.le
  apply (Submodule.isCompl_iff_disjoint _ _ hdim).mpr
  have hd := B.generalized_eigenvec_disjoint_range_ker 1
  rw [Module.End.genEigenrange_nat, Module.End.genEigenspace_nat, one_smul] at hd
  exact hd

/-- Every vector splits into its image and kernel components. -/
theorem fitting_decompose (B : Module.End k V) (x : V) :
    ∃ u ∈ fittingImage B, ∃ t ∈ fittingKernel B, u + t = x := by
  apply Submodule.mem_sup.mp
  rw [(fitting_isCompl B).codisjoint.eq_top]
  exact Submodule.mem_top

/-- A vector fixed by B lies in the Fitting kernel. -/
theorem mem_fittingKernel_of_fixed {B : Module.End k V} {x : V}
    (hx : B x = x) : x ∈ fittingKernel B := by
  apply Module.End.ker_pow_le_ker_pow_finrank (B - 1) 1
  rw [pow_one, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, hx, sub_self]

omit [FiniteDimensional k V] in
/-- The displacement sends its Fitting image into itself. -/
theorem fittingImage_stable (B : Module.End k V) (x : V)
    (hx : x ∈ fittingImage B) : (B - 1) x ∈ fittingImage B := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(B - 1) y, ?_⟩
  change (((B - 1) ^ Module.finrank k V) * (B - 1)) y =
    ((B - 1) * (B - 1) ^ Module.finrank k V) y
  rw [← pow_succ, ← pow_succ']

/-- Invertibility of B minus the identity on its Fitting image. -/
theorem fittingImage_bijective (B : Module.End k V) :
    Function.Bijective ((B - 1).restrict (fittingImage_stable B)) := by
  let R := (B - 1).restrict (fittingImage_stable B)
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hz : (B - 1) (x : V) = 0 := congrArg (fun y : fittingImage B => (y : V)) hx
    rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hz
    have hzero : (x : V) = 0 := Submodule.disjoint_def.mp
      (fitting_isCompl B).disjoint _ x.property (mem_fittingKernel_of_fixed hz)
    exact (Submodule.mem_bot k).mpr (Subtype.ext hzero)
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

end FittingDecomposition

section SubactionSplitting

variable {k Γ V : Type*} [Field k] [CommGroup Γ] [AddCommGroup V] [Module k V]

private theorem commute_displacement_pow (ρ : Γ →* Module.End k V) (b g : Γ)
    (n : ℕ) (x : V) : ((ρ b - 1) ^ n) (ρ g x) = ρ g (((ρ b - 1) ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, LinearMap.sub_apply,
      LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self, map_sub,
      commuting_apply ρ b g]

/-- The whole action preserves the Fitting kernel. -/
theorem fittingKernel_invariant (ρ : Γ →* Module.End k V) (b g : Γ) (x : V)
    (hx : x ∈ fittingKernel (ρ b)) : ρ g x ∈ fittingKernel (ρ b) := by
  rw [fittingKernel, LinearMap.mem_ker] at hx ⊢
  rw [commute_displacement_pow, hx, map_zero]

/-- The whole action preserves the Fitting image. -/
theorem fittingImage_invariant (ρ : Γ →* Module.End k V) (b g : Γ) (x : V)
    (hx : x ∈ fittingImage (ρ b)) : ρ g x ∈ fittingImage (ρ b) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨ρ g y, commute_displacement_pow ρ b g _ y⟩

end SubactionSplitting

section VerticalCriterion

variable {k Γ L : Type*} [Field k] [CommGroup Γ] [LieRing L] [LieAlgebra k L]
  {ρ : Γ →* Module.End k L} {K : Subgroup Γ} {b : Γ}

/-- Every displacement along the subgroup preserves the vertical ideal. -/
theorem vertical_displacement_mem (ρ : Γ →* Module.End k L) (hb : b ∈ K) (x : L)
    (_hx : x ∈ (displacementIdeal ρ K).toSubmodule) :
    (ρ b - 1) x ∈ (displacementIdeal ρ K).toSubmodule :=
  sub_mem_displacementIdeal hb x

variable [FiniteDimensional k L]

/-- Even for a nongeneric direction the stable image is vertical. -/
theorem fittingImage_le_displacementIdeal (ρ : Γ →* Module.End k L) (hb : b ∈ K) :
    fittingImage (ρ b) ≤ (displacementIdeal ρ K).toSubmodule := by
  intro x hx
  obtain ⟨y, hy⟩ := (fittingImage_bijective (ρ b)).2 ⟨x, hx⟩
  have he : ρ b (y : L) - (y : L) = x :=
    congrArg (fun z : fittingImage (ρ b) => (z : L)) hy
  rw [← he]
  exact sub_mem_displacementIdeal hb _

/-- In the absence of vertical fixed vectors, the stable image is the
full displacement ideal and the generalized one-space is fixed pointwise. -/
theorem fitting_eq_of_vertical_disjoint (hb : b ∈ K)
    (hu : UnipotentOn ρ K (fittingKernel (ρ b)))
    (hd : Disjoint (displacementIdeal ρ K).toSubmodule (subactionFixedSpace ρ K)) :
    (displacementIdeal ρ K).toSubmodule = fittingImage (ρ b) ∧
      fittingKernel (ρ b) = subactionFixedSpace ρ K := by
  let D := (displacementIdeal ρ K).toSubmodule
  let T := fittingKernel (ρ b)
  have hDT : D ⊓ T = ⊥ := by
    by_contra hne
    have hs (g : Γ) (hg : g ∈ K) (x : L) (hx : x ∈ D ⊓ T) : ρ g x ∈ D ⊓ T := by
      refine ⟨?_, fittingKernel_invariant ρ b g x hx.2⟩
      have h : ρ g x - x ∈ D := sub_mem_displacementIdeal hg x
      change ρ g x ∈ D
      simpa only [sub_add_cancel] using D.add_mem h hx.1
    obtain ⟨x, hx, hx0, hfix⟩ := exists_fixed_of_unipotentOn hne hs
      (fun g hg x hx => hu g hg x hx.2)
    exact hx0 (Submodule.disjoint_def.mp hd x hx.1 hfix)
  have hzero (x : L) (hx : x ∈ D) (ht : x ∈ T) : x = 0 := by
    have h : x ∈ D ⊓ T := ⟨hx, ht⟩
    rw [hDT] at h
    exact (Submodule.mem_bot k).mp h
  have hU := fittingImage_le_displacementIdeal ρ hb
  constructor
  · refine le_antisymm ?_ hU
    intro x hx
    obtain ⟨u, hu', t, ht, rfl⟩ := fitting_decompose (ρ b) x
    have htd : t ∈ D := by
      simpa only [add_sub_cancel_left] using D.sub_mem hx (hU hu')
    rw [hzero t htd ht, add_zero]
    exact hu'
  · apply le_antisymm
    · intro x hx g hg
      apply sub_eq_zero.mp
      exact hzero _ (sub_mem_displacementIdeal hg x)
        (T.sub_mem (fittingKernel_invariant ρ b g x hx) hx)
    · intro x hx
      exact mem_fittingKernel_of_fixed (hx b hb)

/-- The Fitting test of Lemma 4.1(ii). The existence of a Lie ideal with
underlying space U expresses the bracket closure condition on U. -/
theorem vertical_fixedSpace_criterion (hb : b ∈ K)
    (hu : UnipotentOn ρ K (fittingKernel (ρ b))) :
    Disjoint (displacementIdeal ρ K).toSubmodule (subactionFixedSpace ρ K) ↔
      (∃ I : LieIdeal k L, I.toSubmodule = fittingImage (ρ b)) ∧
        fittingKernel (ρ b) = subactionFixedSpace ρ K := by
  constructor
  · intro hd
    obtain ⟨hD, hT⟩ := fitting_eq_of_vertical_disjoint hb hu hd
    exact ⟨⟨_, hD⟩, hT⟩
  · rintro ⟨⟨I, hI⟩, hT⟩
    have hle : displacementIdeal ρ K ≤ I := by
      apply displacementIdeal_le_iff.mpr
      intro g hg x
      obtain ⟨u, hu', t, ht, rfl⟩ := fitting_decompose (ρ b) x
      rw [hT] at ht
      change ρ g (u + t) - (u + t) ∈ I.toSubmodule
      rw [hI, map_add, ht g hg, add_sub_add_right_eq_sub]
      exact (fittingImage _).sub_mem (fittingImage_invariant ρ b g u hu') hu'
    rw [← hT]
    apply (fitting_isCompl (ρ b)).disjoint.mono_left
    rw [← hI]
    exact hle

/-- Under the test, taking the Lie ideal generated by the Fitting image
gives precisely the displacement ideal. -/
theorem lieSpan_fittingImage_eq (hb : b ∈ K)
    (hu : UnipotentOn ρ K (fittingKernel (ρ b)))
    (hd : Disjoint (displacementIdeal ρ K).toSubmodule (subactionFixedSpace ρ K)) :
    LieSubmodule.lieSpan k L (fittingImage (ρ b) : Set L) = displacementIdeal ρ K := by
  rw [← (fitting_eq_of_vertical_disjoint hb hu hd).1]
  exact LieSubmodule.lieSpan_eq _

private theorem bijective_on_fittingImage (B : Module.End k L) (U : Submodule k L)
    (he : U = fittingImage B) (hs : ∀ x ∈ U, (B - 1) x ∈ U) :
    Function.Bijective ((B - 1).restrict hs) := by
  subst U
  exact fittingImage_bijective B

/-- Invertibility of the chosen displacement on the vertical ideal. -/
theorem vertical_displacement_bijective (hb : b ∈ K)
    (hu : UnipotentOn ρ K (fittingKernel (ρ b)))
    (hd : Disjoint (displacementIdeal ρ K).toSubmodule (subactionFixedSpace ρ K)) :
    Function.Bijective ((ρ b - 1).restrict (vertical_displacement_mem ρ hb)) :=
  bijective_on_fittingImage _ _ (fitting_eq_of_vertical_disjoint hb hu hd).1 _

end VerticalCriterion

end SmoothDynamics.RankOne
