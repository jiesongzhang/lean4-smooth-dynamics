/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Detection

/-!
# Characters on the scalar-extended abelianization

We prove the character test for a nonzero displacement quotient. A character
is a homomorphism into the multiplicative monoid of the extension field.
Its values are automatically units since the domain is a group. We realize
a covector on the scalar-extended abelianization as a linear map on the
original Lie algebra with values in the extension field that kills brackets.

We first find a common eigenvector inside any nonzero invariant subspace.
Applied to the pullback action on the fixed abelian covectors, this produces
a character of the full group that restricts trivially to the subgroup.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

section JointEigenvector

variable {k Γ V : Type*} [Field k] [CommGroup Γ] [AddCommGroup V] [Module k V]

/-- A commuting representation over an algebraically closed field has a
common eigenvector in each nonzero invariant subspace. -/
theorem exists_character_in_submodule [FiniteDimensional k V] [IsAlgClosed k]
    (ρ : Γ →* Module.End k V) {W : Submodule k V}
    (hne : W ≠ ⊥) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) :
    ∃ χ : Γ →* k, ∃ x ∈ W, x ≠ 0 ∧ ∀ g, ρ g x = χ g • x := by
  classical
  let P (n : ℕ) : Prop := ∃ U : Submodule k V, U ≤ W ∧ U ≠ ⊥ ∧
    (∀ g, ∀ x ∈ U, ρ g x ∈ U) ∧ Module.finrank k U = n
  have hex : ∃ n, P n := ⟨_, W, le_rfl, hne, hW, rfl⟩
  obtain ⟨U, hUW, hU, hs, hdim⟩ := Nat.find_spec hex
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
  have hev (g : Γ) : ∃ c : k, ρ g x = c • x := by
    let T : Module.End k U := (ρ g).restrict (hs g)
    obtain ⟨c, hc⟩ := T.exists_eigenvalue
    obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
    have hgy : ρ g (y : V) = c • (y : V) :=
      congrArg (fun z : U => (z : V)) hy.apply_eq_smul
    let A := U ⊓ (ρ g).eigenspace c
    have hA : A ≠ ⊥ := by
      have hyA : (y : V) ∈ A := ⟨y.property, Module.End.mem_eigenspace_iff.mpr hgy⟩
      intro he
      rw [he] at hyA
      exact hy.2 (Subtype.ext ((Submodule.mem_bot k).mp hyA))
    have ha (t : Γ) (z : V) (hz : z ∈ A) : ρ t z ∈ A := by
      have hgz : ρ g z = c • z := Module.End.mem_eigenspace_iff.mp hz.2
      refine ⟨hs t z hz.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [commuting_apply ρ g t, hgz, map_smul]
    have hle : U ≤ A := by
      by_contra hn
      have hlt : A < U := lt_of_le_not_ge inf_le_left hn
      have hd := Submodule.finrank_lt_finrank_of_lt hlt
      rw [hdim] at hd
      exact Nat.find_min hex hd ⟨A, hlt.le.trans hUW, hA, ha, rfl⟩
    exact ⟨c, Module.End.mem_eigenspace_iff.mp (hle hx).2⟩
  let c (g : Γ) := Classical.choose (hev g)
  have hc (g : Γ) : ρ g x = c g • x := Classical.choose_spec (hev g)
  let χ : Γ →* k :=
    { toFun := c
      map_one' := by
        apply smul_left_injective k hx0
        change c 1 • x = (1 : k) • x
        rw [← hc, map_one, one_apply_eq_self, one_smul]
      map_mul' := by
        intro g t
        apply smul_left_injective k hx0
        change c (g * t) • x = (c g * c t) • x
        rw [← hc, map_mul, mul_apply_eq_comp, hc t, map_smul, hc g, mul_smul, smul_comm] }
  exact ⟨χ, x, hUW hx, hx0, hc⟩

end JointEigenvector

section Extension

variable {k F Γ L : Type*} [Field k] [Field F] [Algebra k F] [CommGroup Γ]
  [LieRing L] [LieAlgebra k L] {ρ : Γ →* Module.End k L} {K : Subgroup Γ}

/-- A character occurring on the abelianization, as detected by an
extension-valued eigenfunctional. -/
def IsAbelianCharacter (ρ : Γ →* Module.End k L) (χ : Γ →* F) : Prop :=
  ∃ f : L →ₗ[k] F, f ≠ 0 ∧ (∀ x y : L, f ⁅x, y⁆ = 0) ∧
    ∀ (g : Γ) (x : L), f (ρ g x) = χ g * f x

/-- Pullback action on extension-valued covectors. -/
def extendedPullback (F : Type*) [Field F] [Algebra k F] (ρ : Γ →* Module.End k L) :
    Γ →* Module.End F (L →ₗ[k] F) where
  toFun g :=
    { toFun := fun f => f.comp (ρ g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (ρ 1 x) = f x
    rw [map_one, one_apply_eq_self]
  map_mul' := by
    intro g t
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (ρ (g * t) x) = f (ρ t (ρ g x))
    rw [mul_comm g t, map_mul, mul_apply_eq_comp]

/-- Evaluating on a basis shows finite dimensionality over the larger field
without any finiteness condition on the extension. -/
theorem extendedDual_finite [FiniteDimensional k L] :
    FiniteDimensional F (L →ₗ[k] F) := by
  let b := Module.Free.chooseBasis k L
  let T : (L →ₗ[k] F) →ₗ[F] (Module.Free.ChooseBasisIndex k L → F) :=
    { toFun := fun f i => f (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective T
  intro f h he
  exact b.ext fun i => congrFun he i

/-- Fixed covectors on the abelianization after extending scalars. -/
def extendedFixedAbelian (F : Type*) [Field F] [Algebra k F] (ρ : Γ →* Module.End k L)
    (K : Subgroup Γ) : Submodule F (L →ₗ[k] F) where
  carrier := {f | (∀ x y : L, f ⁅x, y⁆ = 0) ∧ ∀ g ∈ K, ∀ x : L, f (ρ g x) = f x}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    intro f h hf hh
    constructor
    · intro x y
      rw [LinearMap.add_apply, hf.1 x y, hh.1 x y, add_zero]
    · intro g hg x
      rw [LinearMap.add_apply, LinearMap.add_apply, hf.2 g hg, hh.2 g hg]
  smul_mem' := by
    intro a f hf
    constructor
    · intro x y
      rw [LinearMap.smul_apply, hf.1 x y, smul_zero]
    · intro g hg x
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.2 g hg]

/-- Pullback by the ambient group preserves this space. -/
theorem extendedFixedAbelian_invariant (hρ : PreservesLieBracket ρ) (g : Γ)
    (f : L →ₗ[k] F) (hf : f ∈ extendedFixedAbelian F ρ K) :
    extendedPullback F ρ g f ∈ extendedFixedAbelian F ρ K := by
  constructor
  · intro x y
    change f (ρ g ⁅x, y⁆) = 0
    rw [hρ g x y, hf.1]
  · intro t ht x
    change f (ρ g (ρ t x)) = f (ρ g x)
    rw [commuting_apply ρ g t, hf.2 t ht]

/-- Lifting a nonzero invariant covector to the larger field. -/
theorem extendedFixedAbelian_ne_bot (F : Type*) [Field F] [Algebra k F]
    (h : HasFixedAbelianCovector ρ K) : extendedFixedAbelian F ρ K ≠ ⊥ := by
  obtain ⟨f, hf, hbr, hfix⟩ := h
  let c : L →ₗ[k] F := (Algebra.linearMap k F).comp f
  have hc : c ∈ extendedFixedAbelian F ρ K := by
    constructor
    · intro x y
      change algebraMap k F (f ⁅x, y⁆) = 0
      rw [hbr, map_zero]
    · intro g hg x
      change algebraMap k F (f (ρ g x)) = algebraMap k F (f x)
      rw [hfix g hg]
  intro he
  rw [he, Submodule.mem_bot] at hc
  apply hf
  apply LinearMap.ext
  intro x
  apply (algebraMap k F).injective
  rw [LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun hc x

/-- A character trivial on the subgroup supplies a nonzero fixed covector
over the original field by applying a linear functional of the extension. -/
theorem IsAbelianCharacter.fixed_of_le_ker {χ : Γ →* F}
    (hχ : IsAbelianCharacter ρ χ) (hK : K ≤ χ.ker) :
    HasFixedAbelianCovector ρ K := by
  obtain ⟨f, hf, hbr, heig⟩ := hχ
  have hne : ∃ x : L, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_ne_zero k hx
  refine ⟨p.comp f, ?_, ?_, ?_⟩
  · intro h
    exact hp (LinearMap.congr_fun h x)
  · intro u v
    change p (f ⁅u, v⁆) = 0
    rw [hbr, map_zero]
  · intro g hg y
    change p (f (ρ g y)) = p (f y)
    rw [heig, MonoidHom.mem_ker.mp (hK hg), one_mul]

/-- A common fixed covector on the abelianization is equivalent to the
occurrence of a character of the ambient group trivial on the subgroup. -/
theorem fixedAbelianCovector_iff_character (F : Type*) [Field F] [Algebra k F]
    [IsAlgClosed F] [FiniteDimensional k L] (hρ : PreservesLieBracket ρ) :
    HasFixedAbelianCovector ρ K ↔ ∃ χ : Γ →* F, IsAbelianCharacter ρ χ ∧ K ≤ χ.ker := by
  constructor
  · intro h
    have : FiniteDimensional F (L →ₗ[k] F) := extendedDual_finite
    obtain ⟨χ, f, hf, hf0, heig⟩ := exists_character_in_submodule (extendedPullback F ρ)
      (extendedFixedAbelian_ne_bot F h) (extendedFixedAbelian_invariant hρ)
    refine ⟨χ, ⟨f, hf0, hf.1, ?_⟩, ?_⟩
    · intro g x
      exact LinearMap.congr_fun (heig g) x
    · intro g hg
      rw [MonoidHom.mem_ker]
      apply smul_left_injective F hf0
      change χ g • f = (1 : F) • f
      rw [← heig, one_smul]
      apply LinearMap.ext
      intro x
      exact hf.2 g hg x
  · rintro ⟨χ, hχ, hk⟩
    exact hχ.fixed_of_le_ker hk

/-- The abelianization character test in Lemma 4.1(i). This holds over any
ground field with an algebraically closed extension. It does not require a
generic element, a torsion condition or a choice of simultaneous eigenbasis. -/
theorem displacementIdeal_ne_top_iff_character (F : Type*) [Field F] [Algebra k F]
    [IsAlgClosed F] [FiniteDimensional k L] [LieAlgebra.IsSolvable L]
    (hρ : PreservesLieBracket ρ) :
    displacementIdeal ρ K ≠ ⊤ ↔ ∃ χ : Γ →* F, IsAbelianCharacter ρ χ ∧ K ≤ χ.ker :=
  displacementIdeal_ne_top_iff.trans (fixedAbelianCovector_iff_character F hρ)

end Extension

end SmoothDynamics.RankOne
