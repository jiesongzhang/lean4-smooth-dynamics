/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Displacement
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Descent to the ground field and the induced action

The shift from the complexified spectral test to the real displacement ideal
uses an embedding into the tensor product. The action on the quotient is
constructed for any abelian acting group and any subgroup. In particular, a
surjection to an infinite cyclic group gives an action of that cyclic group
on the quotient by the displacements of its kernel.
-/

@[expose] public section

open scoped TensorProduct

namespace SmoothDynamics.RankOne

section ScalarExtension

variable {k F V : Type*} [Field k] [Field F] [Algebra k F]
  [AddCommGroup V] [Module k V]

/-- With no nontrivial torsion eigenvalues over a splitting field, every
periodic vector over the original field is fixed. -/
theorem fixed_of_noTorsion_baseChange [CharZero F] [IsAlgClosed F]
    [FiniteDimensional k V] {T : Module.End k V}
    (hT : NoTorsionEigenvalues (T.baseChange F)) {n : ℕ} (hn : 0 < n)
    {v : V} (hv : (T ^ n) v = v) : T v = v := by
  let b := Module.Free.chooseBasis k V
  have : FiniteDimensional F (F ⊗[k] V) := Module.Finite.of_basis (b.baseChange F)
  let U : Module.End F (F ⊗[k] V) := T.baseChange F
  let w := (1 : F) ⊗ₜ[k] v
  have hw : (U ^ n) w = w := by
    dsimp only [U, w]
    rw [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul, hv]
  have hinj : Function.Injective ((∑ i ∈ Finset.range n, U ^ i) : Module.End F (F ⊗[k] V)) :=
    LinearMap.injective_iff_surjective.mpr (geomSum_surjective_of_spectrum hT hn)
  have hz : (U - 1) w = 0 := by
    apply hinj
    rw [map_zero]
    have he := LinearMap.congr_fun (geom_sum_mul U n) w
    rw [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.sub_apply,
      one_apply_eq_self, one_apply_eq_self, hw, sub_self] at he
    exact he
  rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hz
  change T.baseChange F ((1 : F) ⊗ₜ[k] v) = (1 : F) ⊗ₜ[k] v at hz
  rw [LinearMap.baseChange_tmul] at hz
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  have hcoord := congrArg (fun z : F ⊗[k] V => (b.baseChange F).repr z i) hz
  rw [Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul] at hcoord
  exact smul_left_injective k (one_ne_zero : (1 : F) ≠ 0) hcoord

/-- Finite-index invariance of the ground-field displacement ideal, with
the torsion condition tested only after extending scalars. Taking k real
and F complex gives the form used by the manuscript. -/
theorem displacementIdeal_eq_of_baseChange [CharZero k] [CharZero F] [IsAlgClosed F]
    {Γ L : Type*} [Group Γ] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    {ρ : Γ →* Module.End k L} {H K : Subgroup Γ} (hle : H ≤ K) (hfin : H.relIndex K ≠ 0)
    (hρ : ∀ g ∈ K, NoTorsionEigenvalues ((ρ g).baseChange F)) :
    displacementIdeal ρ H = displacementIdeal ρ K :=
  displacementIdeal_eq_of_fixed hle hfin fun g hg _ hn _ hv =>
    fixed_of_noTorsion_baseChange (hρ g hg) hn hv

end ScalarExtension

section Naturality

variable {k Γ L M : Type*} [Field k] [Group Γ] [LieRing L] [LieAlgebra k L]
  [LieRing M] [LieAlgebra k M] {ρ : Γ →* Module.End k L} {σ : Γ →* Module.End k M}
  {K : Subgroup Γ}

/-- Intertwining on the subgroup suffices to carry the displacement ideal
into the corresponding ideal. -/
theorem displacementIdeal_map_le (f : L →ₗ⁅k⁆ M)
    (hf : ∀ g ∈ K, ∀ x : L, f (ρ g x) = σ g (f x)) :
    LieIdeal.map f (displacementIdeal ρ K) ≤ displacementIdeal σ K := by
  rw [LieIdeal.map_le_iff_le_comap, displacementIdeal_le_iff]
  intro g hg x
  rw [LieIdeal.mem_comap, map_sub, hf g hg]
  exact sub_mem_displacementIdeal hg (f x)

/-- For a surjective intertwiner the image is the entire displacement ideal. -/
theorem displacementIdeal_map_eq (f : L →ₗ⁅k⁆ M) (hs : Function.Surjective f)
    (hf : ∀ g ∈ K, ∀ x : L, f (ρ g x) = σ g (f x)) :
    LieIdeal.map f (displacementIdeal ρ K) = displacementIdeal σ K := by
  refine le_antisymm (displacementIdeal_map_le f hf) (displacementIdeal_le_iff.mpr ?_)
  intro g hg y
  obtain ⟨x, rfl⟩ := hs y
  rw [← hf g hg, ← map_sub]
  exact LieIdeal.mem_map (sub_mem_displacementIdeal hg x)

end Naturality

section InducedAction

variable {k Γ L : Type*} [Field k] [CommGroup Γ] [LieRing L] [LieAlgebra k L]
  {ρ : Γ →* Module.End k L}

/-- The representation is by Lie algebra morphisms. -/
def PreservesLieBracket (τ : Γ →* Module.End k L) : Prop :=
  ∀ (g : Γ) (x y : L), τ g ⁅x, y⁆ = ⁅τ g x, τ g y⁆

/-- The multiplication rule and commutativity give equality of the two iterates. -/
theorem commuting_apply {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Γ →* Module.End k V) (g t : Γ) (x : V) :
    ρ g (ρ t x) = ρ t (ρ g x) := by
  change (ρ g * ρ t) x = (ρ t * ρ g) x
  rw [← map_mul, ← map_mul, mul_comm g t]

/-- The displacement ideal is invariant under the ambient action. -/
theorem displacementIdeal_map_action (hρ : PreservesLieBracket ρ) (K : Subgroup Γ) (g : Γ) :
    LieIdeal.map ({ ρ g with map_lie' := fun {x y} => hρ g x y } : L →ₗ⁅k⁆ L)
        (displacementIdeal ρ K) =
      displacementIdeal ρ K := by
  apply displacementIdeal_map_eq
  · intro x
    refine ⟨ρ g⁻¹ x, ?_⟩
    change (ρ g * ρ g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  · intro t _ x
    exact commuting_apply ρ g t x

/-- The whole action descends. It still preserves the Lie bracket, the subgroup acts
trivially and the value on every quotient vector is forced by the quotient map. -/
theorem displacementAction_existsUnique (hρ : PreservesLieBracket ρ) (K : Subgroup Γ) :
    ∃! σ : Γ →* Module.End k (L ⧸ displacementIdeal ρ K),
      (∀ (g : Γ) (x : L),
        σ g ((displacementIdeal ρ K).mkQ x) = (displacementIdeal ρ K).mkQ (ρ g x)) ∧
      PreservesLieBracket σ ∧ K ≤ σ.ker := by
  let I := displacementIdeal ρ K
  have hex (g : Γ) : ∃ q : (L ⧸ I) →ₗ⁅k⁆ (L ⧸ I), ∀ x, q (I.mkQ x) = I.mkQ (ρ g x) := by
    let f : L →ₗ⁅k⁆ L := { ρ g with map_lie' := fun {x y} => hρ g x y }
    have h (t : Γ) (ht : t ∈ K) (x : L) : (I.mkQ.comp f) (ρ t x) = (I.mkQ.comp f) x := by
      change I.mkQ (ρ g (ρ t x)) = I.mkQ (ρ g x)
      rw [commuting_apply ρ g t]
      exact displacement_mkQ_invariant ht _
    exact (displacement_existsUnique_lift (I.mkQ.comp f) h).exists
  let T (g : Γ) := Classical.choose (hex g)
  have hT (g : Γ) (x : L) : T g (I.mkQ x) = I.mkQ (ρ g x) :=
    Classical.choose_spec (hex g) x
  let σ : Γ →* Module.End k (L ⧸ I) :=
    { toFun := fun g => (T g).toLinearMap
      map_one' := by
        apply LinearMap.ext
        intro y
        obtain ⟨x, rfl⟩ := I.surjective_mkQ y
        change T 1 (I.mkQ x) = I.mkQ x
        rw [hT, map_one, one_apply_eq_self]
      map_mul' := by
        intro g t
        apply LinearMap.ext
        intro y
        obtain ⟨x, rfl⟩ := I.surjective_mkQ y
        change T (g * t) (I.mkQ x) = T g (T t (I.mkQ x))
        rw [hT, hT, hT, map_mul, mul_apply_eq_comp] }
  have hσ : PreservesLieBracket σ := fun g x y => LieHom.map_lie (T g) x y
  have hk : K ≤ σ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := I.surjective_mkQ y
    change T g (I.mkQ x) = I.mkQ x
    exact (hT g x).trans (displacement_mkQ_invariant hg x)
  refine ⟨σ, ⟨hT, hσ, hk⟩, ?_⟩
  intro σ' hσ'
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := I.surjective_mkQ y
  exact (hσ'.1 g x).trans (hT g x).symm

/-- For a surjective character the quotient representation factors uniquely through
the target of the character. In particular this yields the cyclic representation
when the target is the infinite cyclic group. -/
theorem displacementFactor_existsUnique {Δ : Type*} [CommGroup Δ]
    (hρ : PreservesLieBracket ρ) (π : Γ →* Δ) (hπ : Function.Surjective π) :
    ∃! τ : Δ →* Module.End k (L ⧸ displacementIdeal ρ π.ker),
      (∀ (g : Γ) (x : L),
        τ (π g) ((displacementIdeal ρ π.ker).mkQ x) =
          (displacementIdeal ρ π.ker).mkQ (ρ g x)) ∧
      PreservesLieBracket τ := by
  let I := displacementIdeal ρ π.ker
  obtain ⟨σ, ⟨hσ, hlie, hk⟩, _⟩ := displacementAction_existsUnique hρ π.ker
  let e := QuotientGroup.liftEquiv π.ker hπ rfl
  let τ := (QuotientGroup.lift π.ker σ hk).comp e.symm.toMonoidHom
  have ht (g : Γ) : τ (π g) = σ g := by
    have he : e.symm (π g) = (g : Γ ⧸ π.ker) := e.symm_apply_apply (g : Γ ⧸ π.ker)
    change (QuotientGroup.lift π.ker σ hk) (e.symm (π g)) = σ g
    rw [he, QuotientGroup.lift_mk]
  have hτ (g : Γ) (x : L) : τ (π g) (I.mkQ x) = I.mkQ (ρ g x) := by
    rw [ht]
    exact hσ g x
  refine ⟨τ, ⟨hτ, ?_⟩, ?_⟩
  · intro d x y
    obtain ⟨g, rfl⟩ := hπ d
    rw [ht]
    exact hlie g x y
  · intro τ' hτ'
    apply MonoidHom.ext
    intro d
    obtain ⟨g, rfl⟩ := hπ d
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := I.surjective_mkQ y
    exact (hτ'.1 g x).trans (hτ g x).symm

end InducedAction

end SmoothDynamics.RankOne
