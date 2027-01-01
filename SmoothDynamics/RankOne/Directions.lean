/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Characters
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finiteness of rank-one directions

This is the algebraic rank-one test following Lemma 4.1. A direction is
the kernel of a surjection onto the infinite cyclic group with nonzero
displacement quotient. If one element has surjective displacements for
all positive powers, each direction is the kernel of a character on the
abelianization. This hypothesis follows from hyperbolicity and is the
only part of hyperbolicity used here.

The finiteness proof allows arbitrary commuting groups. It uses repeated
splitting by the eigenspaces of a single group element that distinguishes
two characters.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

section Finiteness

variable {k Γ V : Type*} [Field k] [CommGroup Γ] [AddCommGroup V] [Module k V]

/-- Characters admitting an eigenvector in a specified subspace. -/
def charactersIn (ρ : Γ →* Module.End k V) (W : Submodule k V) : Set (Γ →* k) :=
  {χ | ∃ x ∈ W, x ≠ 0 ∧ ∀ g, ρ g x = χ g • x}

/-- In finite dimension only finitely many distinct characters can occur.
No finite generation assumption is needed on the group. -/
theorem charactersIn_finite [FiniteDimensional k V] (ρ : Γ →* Module.End k V)
    (W : Submodule k V) : (charactersIn ρ W).Finite := by
  classical
  by_contra hbad
  let P (n : ℕ) := ∃ U : Submodule k V, Module.finrank k U = n ∧ (charactersIn ρ U).Infinite
  have hex : ∃ n, P n := ⟨_, W, rfl, hbad⟩
  obtain ⟨U, hdim, hinf⟩ := Nat.find_spec hex
  obtain ⟨χ, ⟨x, hx, hx0, hχ⟩, ψ, ⟨y, hy, hy0, hψ⟩, hne⟩ := hinf.nontrivial
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ ψ g := by
    by_contra! h
    exact hne (MonoidHom.ext h)
  let A (c : k) := U ⊓ (ρ g).eigenspace c
  have hlt (c : k) : A c < U := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    have h₁ : χ g = c := smul_left_injective k hx0
      ((hχ g).symm.trans (Module.End.mem_eigenspace_iff.mp (h hx).2))
    have h₂ : ψ g = c := smul_left_injective k hy0
      ((hψ g).symm.trans (Module.End.mem_eigenspace_iff.mp (h hy).2))
    exact hg (h₁.trans h₂.symm)
  have hfin (c : k) : (charactersIn ρ (A c)).Finite := by
    by_contra hc
    have hd := Submodule.finrank_lt_finrank_of_lt (hlt c)
    rw [hdim] at hd
    exact Nat.find_min hex hd ⟨A c, rfl, hc⟩
  apply hinf
  refine ((ρ g).finite_hasEigenvalue.biUnion
    (t := fun c => charactersIn ρ (A c)) (fun c _ => hfin c)).subset ?_
  rintro ω ⟨z, hz, hz0, hw⟩
  have hev : (ρ g).HasEigenvector (ω g) z :=
    ⟨Module.End.mem_eigenspace_iff.mpr (hw g), hz0⟩
  exact Set.mem_iUnion₂.mpr ⟨ω g, Module.End.hasEigenvalue_of_hasEigenvector hev,
    z, ⟨hz, hev.1⟩, hz0, hw⟩

end Finiteness

section CyclicKernel

variable {Γ Δ : Type*} [Group Γ] [Group Δ] [IsCyclic Δ]

/-- A subgroup containing the kernel of a cyclic quotient must equal the
kernel if the subgroup misses every positive power of some element. -/
theorem eq_ker_of_cyclic_of_no_pow {π : Γ →* Δ} {H : Subgroup Γ} (hle : π.ker ≤ H)
    {a : Γ} (ha : ∀ n : ℕ, 0 < n → a ^ n ∉ H) : H = π.ker := by
  refine le_antisymm ?_ hle
  intro x hx
  obtain ⟨d, hd⟩ := exists_zpow_surjective Δ
  obtain ⟨m, hm⟩ := hd (π x)
  obtain ⟨n, hn⟩ := hd (π a)
  change d ^ m = π x at hm
  change d ^ n = π a at hn
  have hpow : π (a ^ m) = π (x ^ n) := by
    rw [map_zpow, map_zpow, ← hn, ← hm, ← zpow_mul, ← zpow_mul, mul_comm n m]
  have hk : (x ^ n)⁻¹ * a ^ m ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hpow, inv_mul_cancel]
  have ham := (H.mul_mem_cancel_left (H.inv_mem (H.zpow_mem hx n))).mp (hle hk)
  have hm0 : m = 0 := by
    cases m with
    | ofNat m =>
      cases m with
      | zero => rfl
      | succ m =>
        change a ^ (↑(m + 1) : ℤ) ∈ H at ham
        rw [zpow_natCast] at ham
        exact (ha _ (Nat.succ_pos m) ham).elim
    | negSucc m =>
      rw [zpow_negSucc, H.inv_mem_iff] at ham
      exact (ha _ (Nat.succ_pos m) ham).elim
  rw [MonoidHom.mem_ker, ← hm, hm0, zpow_zero]

end CyclicKernel

section RankOneTest

variable {k Γ L F : Type*} [Field k] [CommGroup Γ] [LieRing L] [LieAlgebra k L]
  [Field F] [Algebra k F] {ρ : Γ →* Module.End k L} {χ : Γ →* F} {a : Γ}

/-- The collection of directions with an infinite cyclic quotient and a
nonzero maximal trivial quotient. -/
def rankOneDirections (ρ : Γ →* Module.End k L) : Set (Subgroup Γ) :=
  {K | (∃ π : Γ →* Multiplicative ℤ, Function.Surjective π ∧ K = π.ker) ∧
    displacementIdeal ρ K ≠ ⊤}

/-- A surjective displacement rules out the value one on a character. -/
theorem IsAbelianCharacter.notMem_ker (hχ : IsAbelianCharacter ρ χ)
    (ha : Function.Surjective (ρ a - 1 : Module.End k L)) : a ∉ χ.ker := by
  obtain ⟨f, hf, _, heig⟩ := hχ
  intro h
  apply hf
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := ha x
  change f ((ρ a - 1) y) = 0
  rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, heig, MonoidHom.mem_ker.mp h,
    one_mul, sub_self]

variable [FiniteDimensional k L]

/-- Only finitely many characters occur on the abelianization. -/
theorem abelianCharacters_finite (F : Type*) [Field F] [Algebra k F]
    (ρ : Γ →* Module.End k L) :
    Set.Finite {χ : Γ →* F | IsAbelianCharacter ρ χ} := by
  have : FiniteDimensional F (L →ₗ[k] F) := extendedDual_finite
  apply (charactersIn_finite (extendedPullback F ρ) ⊤).subset
  rintro ω ⟨f, hf, _, heig⟩
  exact ⟨f, Submodule.mem_top, hf, fun g => LinearMap.ext (heig g)⟩

variable [LieAlgebra.IsSolvable L]

/-- For a cyclic quotient, the subgroup defining a nonzero trivial quotient
must be the entire kernel of a character. -/
theorem displacementIdeal_ker_ne_top_iff_character_kernel
    (F : Type*) [Field F] [Algebra k F] [IsAlgClosed F]
    {Δ : Type*} [Group Δ] [IsCyclic Δ] (π : Γ →* Δ)
    (hρ : PreservesLieBracket ρ)
    (ha : ∀ n : ℕ, 0 < n → Function.Surjective (ρ a ^ n - 1 : Module.End k L)) :
    displacementIdeal ρ π.ker ≠ ⊤ ↔
      ∃ ω : Γ →* F, IsAbelianCharacter ρ ω ∧ ω.ker = π.ker := by
  rw [displacementIdeal_ne_top_iff_character F hρ]
  constructor
  · rintro ⟨ω, hω, hle⟩
    refine ⟨ω, hω, eq_ker_of_cyclic_of_no_pow (a := a) hle ?_⟩
    intro n hn
    apply hω.notMem_ker
    rw [map_pow]
    exact ha n hn
  · rintro ⟨ω, hω, he⟩
    exact ⟨ω, hω, he.ge⟩

/-- Rank-one directions are exactly the character kernels admitting the
infinite cyclic quotient. This criterion is independent of a choice of sign. -/
theorem rankOneDirections_eq_character_kernels (F : Type*) [Field F] [Algebra k F]
    [IsAlgClosed F] (hρ : PreservesLieBracket ρ)
    (ha : ∀ n : ℕ, 0 < n → Function.Surjective (ρ a ^ n - 1 : Module.End k L)) :
    rankOneDirections ρ = (fun ω : Γ →* F => ω.ker) ''
      {ω | IsAbelianCharacter ρ ω ∧
        ∃ π : Γ →* Multiplicative ℤ, Function.Surjective π ∧ ω.ker = π.ker} := by
  ext K
  constructor
  · rintro ⟨⟨π, hπ, rfl⟩, hd⟩
    obtain ⟨ω, hω, he⟩ :=
      (displacementIdeal_ker_ne_top_iff_character_kernel F π hρ ha).mp hd
    exact ⟨ω, ⟨hω, π, hπ, he⟩, he⟩
  · rintro ⟨ω, ⟨hω, π, hπ, he⟩, rfl⟩
    refine ⟨⟨π, hπ, he⟩, ?_⟩
    exact (hω.fixed_of_le_ker le_rfl).ne_top

/-- Finiteness of the algebraic rank-one directions. -/
theorem rankOneDirections_finite (F : Type*) [Field F] [Algebra k F] [IsAlgClosed F]
    (hρ : PreservesLieBracket ρ)
    (ha : ∀ n : ℕ, 0 < n → Function.Surjective (ρ a ^ n - 1 : Module.End k L)) :
    (rankOneDirections ρ).Finite := by
  rw [rankOneDirections_eq_character_kernels F hρ ha]
  apply Set.Finite.image
  exact (abelianCharacters_finite F ρ).subset (fun _ h => h.1)

/-- Ground-field form of finiteness. It suffices that some element has
no nonzero periodic vector. -/
theorem rankOneDirections_finite_of_no_periodic (hρ : PreservesLieBracket ρ)
    (ha : ∀ n : ℕ, 0 < n → ∀ x : L, (ρ a ^ n) x = x → x = 0) :
    (rankOneDirections ρ).Finite := by
  apply rankOneDirections_finite (AlgebraicClosure k) (a := a) hρ
  intro n hn
  apply LinearMap.surjective_of_injective
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hx
  exact (Submodule.mem_bot k).mpr (ha n hn x hx)

end RankOneTest

section TorsionConvention

variable {Γ : Type*} [CommGroup Γ] [Group.FG Γ]

private theorem finite_of_finite_orders (h : ∀ x : Γ, IsOfFinOrder x) : Finite Γ := by
  obtain ⟨t, he, ht⟩ := Group.fg_iff.mp (inferInstance : Group.FG Γ)
  have hs : (Subgroup.closure t : Set Γ).Finite := by
    clear he
    induction t, ht using Set.Finite.induction_on with
    | empty => simp
    | @insert x s _ _ ih =>
      rw [Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure]
      have hx : (Subgroup.zpowers x : Set Γ).Finite :=
        Set.finite_coe_iff.mp (h x).finite_zpowers
      apply (Set.Finite.image2 (· * ·) hx ih).subset
      intro y hy
      exact Subgroup.mem_sup.mp hy
  rw [he] at hs
  exact Set.finite_univ_iff.mp hs

private theorem finiteIndex_power {m : ℕ} (hm : 0 < m) :
    (powMonoidHom (α := Γ) m).range.FiniteIndex := by
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply finite_of_finite_orders
  intro x
  induction x using QuotientGroup.induction_on with
  | _ y =>
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨m, hm, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨y, rfl⟩

/-- A uniform power kills the torsion in a finitely generated abelian
group. Stabilization of the factorial kernels avoids a decomposition
into cyclic factors. -/
theorem exists_power_no_torsion (Γ : Type*) [CommGroup Γ] [Group.FG Γ] :
    ∃ m : ℕ, 0 < m ∧ ∀ g : Γ, ∀ n : ℕ, 0 < n → (g ^ m) ^ n = 1 → g ^ m = 1 := by
  have : Module.Finite ℤ (Additive Γ) := Module.Finite.iff_addGroup_fg.mpr
    (GroupFG.iff_add_fg.mp inferInstance)
  let e := Subgroup.toAddSubgroup (G := Γ) |>.trans AddSubgroup.toIntSubmodule
  let K (i : ℕ) := (powMonoidHom (α := Γ) i.factorial).ker
  have hK : Monotone K := by
    intro i j hij x hx
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one (show x ^ i.factorial = 1 from hx)).trans
        (Nat.factorial_dvd_factorial hij))
  obtain ⟨r, hr⟩ := WellFoundedGT.monotone_chain_condition
    (⟨fun i ↦ e (K i), e.monotone.comp hK⟩ : ℕ →o Submodule ℤ (Additive Γ))
  refine ⟨r.factorial, Nat.factorial_pos r, ?_⟩
  intro g n hn hg
  rw [← pow_mul] at hg
  let j := max r (r.factorial * n)
  have he : K r = K j := e.injective (hr j (le_max_left _ _))
  change g ∈ K r
  rw [he]
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one hg).trans (Nat.dvd_factorial
      (Nat.mul_pos (Nat.factorial_pos r) hn) (le_max_right _ _)))

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [Group.FG Γ] in
/-- An eigenvalue of one element comes from a simultaneous eigencharacter.
Commutativity makes its eigenspace invariant. -/
theorem exists_character_of_eigenvalue [IsAlgClosed k] (ρ : Γ →* Module.End k V)
    (g : Γ) {μ : k} (he : (ρ g).HasEigenvalue μ) :
    ∃ χ ∈ charactersIn ρ ⊤, χ g = μ := by
  have h (a : Γ) (x : V) (hx : x ∈ (ρ g).eigenspace μ) :
      ρ a x ∈ (ρ g).eigenspace μ := by
    rw [Module.End.mem_eigenspace_iff, commuting_apply ρ g a,
      Module.End.mem_eigenspace_iff.mp hx, map_smul]
  obtain ⟨χ, x, hx, hx0, hχ⟩ := exists_character_in_submodule ρ he h
  exact ⟨χ, ⟨x, Submodule.mem_top, hx0, hχ⟩, smul_left_injective k hx0
    ((hχ g).symm.trans (Module.End.mem_eigenspace_iff.mp hx))⟩

/-- Group generated by all simultaneous eigencharacter values. -/
def characterValues (ρ : Γ →* Module.End k V) : Subgroup kˣ :=
  ⨆ χ ∈ charactersIn ρ ⊤, χ.toHomUnits.range

/-- The torsion convention holds simultaneously for products of arbitrary
character values on a single finite-index power subgroup. -/
theorem exists_power_for_characterValues (ρ : Γ →* Module.End k V) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ z ∈ characterValues ρ, ∀ n : ℕ, 0 < n → (z ^ m) ^ n = 1 → z ^ m = 1 := by
  have : Group.FG (characterValues ρ) :=
    Subgroup.FG.biSup (charactersIn_finite ρ ⊤) (fun χ ↦ χ.toHomUnits.range)
      (fun _ _ ↦ inferInstance)
  obtain ⟨m, hm, h⟩ := exists_power_no_torsion (characterValues ρ)
  refine ⟨m, hm, finiteIndex_power hm, ?_⟩
  intro z hz n hn he
  exact congrArg Subtype.val (h ⟨z, hz⟩ n hn (Subtype.ext he))

/-- A single power subgroup works for every element of the representation. -/
theorem exists_power_noTorsionEigenvalues [IsAlgClosed k] (ρ : Γ →* Module.End k V) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ g ∈ (powMonoidHom (α := Γ) m).range, NoTorsionEigenvalues (ρ g) := by
  obtain ⟨m, hm, hi, h⟩ := exists_power_for_characterValues ρ
  refine ⟨m, hm, hi, ?_⟩
  rintro _ ⟨g, rfl⟩ μ he n hn hμ
  obtain ⟨χ, hχ, rfl⟩ := exists_character_of_eigenvalue ρ _ he
  have hz : χ.toHomUnits g ∈ characterValues ρ :=
    (le_iSup₂ (f := fun ψ (_ : ψ ∈ charactersIn ρ ⊤) ↦ ψ.toHomUnits.range) χ hχ)
      (show χ.toHomUnits g ∈ χ.toHomUnits.range from ⟨g, rfl⟩)
  rw [powMonoidHom_apply, map_pow] at hμ ⊢
  have hu : (χ.toHomUnits g ^ m) ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
    exact hμ
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, MonoidHom.coe_toHomUnits] using
    congrArg Units.val (h _ hz n hn hu)

/-- Torsion is removed after extension of scalars, with no splitting
hypothesis on the original representation. -/
theorem exists_power_noTorsion_baseChange (F : Type*) [Field F] [Algebra k F]
    [IsAlgClosed F] (ρ : Γ →* Module.End k V) :
    ∃ m : ℕ, 0 < m ∧ (powMonoidHom (α := Γ) m).range.FiniteIndex ∧
      ∀ g ∈ (powMonoidHom (α := Γ) m).range, NoTorsionEigenvalues ((ρ g).baseChange F) := by
  let σ : Γ →* Module.End F (TensorProduct k F V) :=
    { toFun := fun g ↦ (ρ g).baseChange F
      map_one' := by rw [map_one, LinearMap.baseChange_one]
      map_mul' := fun g h ↦ by rw [map_mul, LinearMap.baseChange_mul] }
  exact exists_power_noTorsionEigenvalues σ

end TorsionConvention

end SmoothDynamics.RankOne
