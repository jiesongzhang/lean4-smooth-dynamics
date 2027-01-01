/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Fitting
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Choosing a single element for the Fitting test

Suppose periodic vectors for elements of a commuting subaction are fixed.
We prove existence of an element whose generalized one-space is precisely
the intersection of all the generalized one-spaces. This is the algebraic
genericity condition in Section 4 of *Rank-one factors and global rigidity
of Anosov actions*. No splitting field or list of weights is used.

Minimize the dimension of the generalized one-space, say at b. Given g,
consider b times successive powers of g. On the Fitting image of b, or
that of g, their fixed spaces are pairwise disjoint. Commutativity makes
these spaces independent, so only finitely many are nonzero. A large power
therefore gives an element with generalized one-space contained in both
of the original ones. Minimality completes the argument.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

section FixedSpaces

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The fixed vectors of A that lie in W. -/
def fixedWithin (W : Submodule k V) (A : Module.End k V) : Submodule k V :=
  W ⊓ LinearMap.ker (A - 1)

/-- Membership in the relative fixed space. -/
theorem mem_fixedWithin {W : Submodule k V} {A : Module.End k V} {x : V} :
    x ∈ fixedWithin W A ↔ x ∈ W ∧ A x = x := by
  rw [fixedWithin, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    one_apply_eq_self, sub_eq_zero]

private theorem preserves_partialSups (P : ℕ → Submodule k V) (A : Module.End k V)
    (hA : ∀ i, ∀ x ∈ P i, A x ∈ P i) (m : ℕ) (x : V) (hx : x ∈ partialSups P m) :
    A x ∈ partialSups P m := by
  induction m generalizing x with
  | zero =>
    rw [partialSups_zero] at hx ⊢
    exact hA _ _ hx
  | succ m ih =>
    rw [partialSups_add_one] at hx ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (ih _ hu) (hA _ _ hv)

/-- For a commuting family preserving W, pairwise disjoint fixed spaces
in W force all but finitely many of the fixed spaces to vanish. -/
theorem fixedWithin_eventually_bot [FiniteDimensional k V] (W : Submodule k V)
    (A : ℕ → Module.End k V) (hs : ∀ n, ∀ x ∈ W, A n x ∈ W)
    (hc : ∀ m n x, A m (A n x) = A n (A m x))
    (hd : ∀ m n, m < n → Disjoint (fixedWithin W (A m)) (fixedWithin W (A n))) :
    ∃ N : ℕ, ∀ n, N ≤ n → fixedWithin W (A n) = ⊥ := by
  let P := fun n => fixedWithin W (A n)
  have hstable (j i : ℕ) (x : V) (hx : x ∈ P i) : (A j - 1) x ∈ P i := by
    obtain ⟨hw, hf⟩ := mem_fixedWithin.mp hx
    rw [LinearMap.sub_apply, one_apply_eq_self]
    refine (P i).sub_mem (mem_fixedWithin.mpr ⟨hs j x hw, ?_⟩) hx
    rw [hc i j, hf]
  have hdis (m n : ℕ) (hmn : m < n) : Disjoint (partialSups P m) (P n) := by
    induction m with
    | zero =>
      rw [partialSups_zero]
      exact hd _ _ hmn
    | succ m ih =>
      rw [partialSups_add_one]
      apply Submodule.disjoint_def.mpr
      intro x hx hn
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      have hz : (A (m + 1) - 1) (u + v) = 0 := by
        apply Submodule.disjoint_def.mp (ih ((Nat.lt_succ_self m).trans hmn)) _
        · have hv0 : (A (m + 1) - 1) v = 0 := hv.2
          rw [map_add, hv0, add_zero]
          exact preserves_partialSups P _ (hstable (m + 1)) m u hu
        · exact hstable _ _ _ hn
      exact Submodule.disjoint_def.mp (hd _ _ hmn) _ ⟨hn.1, hz⟩ hn
  exact IsNoetherian.disjoint_partialSups_eventually_bot P (fun n => hdis n _ (Nat.lt_succ_self n))

end FixedSpaces

section MovingDirection

variable {k Γ V : Type*} [Field k] [CommGroup Γ] [AddCommGroup V] [Module k V]
  {ρ : Γ →* Module.End k V} {b g : Γ}

private theorem fixed_pow_of_fixed (ρ : Γ →* Module.End k V) (g : Γ)
    (x : V) (hx : ρ g x = x) (m : ℕ) : ρ (g ^ m) x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, map_mul, mul_apply_eq_comp, hx, ih]

/-- Fixing two different points of the sequence b times powers of g forces
simultaneous fixedness, provided periodic vectors of g are fixed. -/
theorem simultaneous_fixed_of_two_powers
    (hf : ∀ d : ℕ, 0 < d → ∀ x : V, (ρ g ^ d) x = x → ρ g x = x)
    {m n : ℕ} (hmn : m < n) {x : V}
    (hm : ρ (b * g ^ m) x = x) (hn : ρ (b * g ^ n) x = x) :
    ρ b x = x ∧ ρ g x = x := by
  have h : ρ (g ^ (n - m)) (ρ (b * g ^ m) x) = x := by
    change (ρ (g ^ (n - m)) * ρ (b * g ^ m)) x = x
    rw [← map_mul, mul_comm (g ^ (n - m)), mul_assoc, ← pow_add,
      Nat.add_sub_of_le hmn.le, hn]
  rw [hm, map_pow] at h
  have hg := hf _ (Nat.sub_pos_of_lt hmn) x h
  rw [map_mul, mul_apply_eq_comp, fixed_pow_of_fixed ρ g x hg m] at hm
  exact ⟨hm, hg⟩

variable [FiniteDimensional k V]

private theorem eventually_no_fixed (W : Submodule k V)
    (hs : ∀ t : Γ, ∀ x ∈ W, ρ t x ∈ W)
    (hf : ∀ d : ℕ, 0 < d → ∀ x : V, (ρ g ^ d) x = x → ρ g x = x)
    (hzero : ∀ x ∈ W, ρ b x = x → ρ g x = x → x = 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → fixedWithin W (ρ (b * g ^ n)) = ⊥ := by
  apply fixedWithin_eventually_bot W (fun n => ρ (b * g ^ n))
    (fun _ => hs _) (fun _ _ => commuting_apply ρ _ _)
  intro m n hmn
  apply Submodule.disjoint_def.mpr
  intro x hm hn
  obtain ⟨hw, hm'⟩ := mem_fixedWithin.mp hm
  obtain ⟨hbx, hgx⟩ := simultaneous_fixed_of_two_powers hf hmn hm' (mem_fixedWithin.mp hn).2
  exact hzero x hw hbx hgx

omit [FiniteDimensional k V] in
private theorem zero_of_no_fixed (W : Submodule k V) (A : Module.End k V)
    (hs : ∀ x ∈ W, A x ∈ W) (hz : fixedWithin W A = ⊥)
    (n : ℕ) (x : V) (hx : x ∈ W) (h : ((A - 1) ^ n) x = 0) : x = 0 := by
  induction n generalizing x with
  | zero =>
    rwa [pow_zero, one_apply_eq_self] at h
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self] at h
    have he := ih _ (W.sub_mem (hs x hx) hx) h
    have hx' : x ∈ fixedWithin W A := mem_fixedWithin.mpr ⟨hx, sub_eq_zero.mp he⟩
    rw [hz] at hx'
    exact (Submodule.mem_bot k).mp hx'

omit [FiniteDimensional k V] in
private theorem fittingKernel_le_of_no_fixed {a t : Γ}
    (hz : fixedWithin (fittingImage (ρ t)) (ρ a) = ⊥) :
    fittingKernel (ρ a) ≤ fittingKernel (ρ t) := by
  intro x hx
  have hs (m : ℕ) : ((ρ t - 1) ^ m) x ∈ fittingKernel (ρ a) := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
      exact (fittingKernel _).sub_mem (fittingKernel_invariant ρ a t _ ih) ih
  rw [fittingKernel, LinearMap.mem_ker]
  exact zero_of_no_fixed _ _ (fittingImage_invariant ρ t a) hz (Module.finrank k V)
    _ ⟨x, rfl⟩ (hs _)

/-- Each pair of elements has a common refinement. Large powers work
uniformly in the sequence b times powers of g. -/
theorem eventually_fittingKernel_le_inf
    (hf : ∀ d : ℕ, 0 < d → ∀ x : V, (ρ g ^ d) x = x → ρ g x = x) (b : Γ) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      fittingKernel (ρ (b * g ^ n)) ≤ fittingKernel (ρ b) ⊓ fittingKernel (ρ g) := by
  have hz (t : Γ) (x : V) (hx : x ∈ fittingImage (ρ t)) (ht : ρ t x = x) :
      x = 0 := Submodule.disjoint_def.mp (fitting_isCompl (ρ t)).disjoint x hx
        (mem_fittingKernel_of_fixed ht)
  obtain ⟨N, hN⟩ := eventually_no_fixed (b := b) (fittingImage (ρ b))
    (fittingImage_invariant ρ b) hf (fun x hx hb _ => hz b x hx hb)
  obtain ⟨M, hM⟩ := eventually_no_fixed (b := b) (fittingImage (ρ g))
    (fittingImage_invariant ρ g) hf (fun x hx _ hg => hz g x hx hg)
  refine ⟨max N M, ?_⟩
  intro n hn
  exact le_inf (fittingKernel_le_of_no_fixed (hN n ((le_max_left _ _).trans hn)))
    (fittingKernel_le_of_no_fixed (hM n ((le_max_right _ _).trans hn)))

end MovingDirection

section Genericity

variable {k Γ V : Type*} [Field k] [CommGroup Γ] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Γ →* Module.End k V} {K : Subgroup Γ}

/-- A direction minimizing the dimension of the generalized one-space works
simultaneously for the entire subgroup. -/
theorem unipotentOn_of_minimal_fittingKernel
    (hf : ∀ g ∈ K, ∀ d : ℕ, 0 < d → ∀ x : V, (ρ g ^ d) x = x → ρ g x = x)
    {b : Γ} (hb : b ∈ K) (hmin : ∀ t ∈ K,
      Module.finrank k (fittingKernel (ρ b)) ≤ Module.finrank k (fittingKernel (ρ t))) :
    UnipotentOn ρ K (fittingKernel (ρ b)) := by
  intro g hg x hx
  obtain ⟨N, hN⟩ := eventually_fittingKernel_le_inf (hf g hg) b
  obtain ⟨hle, hle'⟩ := le_inf_iff.mp (hN N le_rfl)
  have hdim := hmin _ (K.mul_mem hb (K.pow_mem hg N))
  have heq := Submodule.eq_of_le_of_finrank_le hle hdim
  rw [← heq] at hx
  exact ⟨Module.finrank k V, hle' hx⟩

/-- The algebraically generic element needed by the Fitting and ideal tests
exists for every subgroup, including subgroups that are not finitely generated. -/
theorem exists_unipotentOn_fittingKernel
    (hf : ∀ g ∈ K, ∀ d : ℕ, 0 < d → ∀ x : V, (ρ g ^ d) x = x → ρ g x = x) :
    ∃ b ∈ K, UnipotentOn ρ K (fittingKernel (ρ b)) := by
  classical
  let P (n : ℕ) := ∃ b ∈ K, Module.finrank k (fittingKernel (ρ b)) = n
  have hex : ∃ n, P n := ⟨_, 1, K.one_mem, rfl⟩
  obtain ⟨b, hb, hdim⟩ := Nat.find_spec hex
  refine ⟨b, hb, unipotentOn_of_minimal_fittingKernel hf hb ?_⟩
  intro t ht
  rw [hdim]
  exact Nat.find_min' hex ⟨t, ht, rfl⟩

/-- Genericity over the ground field follows from a spectral test on a
scalar extension. In particular one can use the complexification. -/
theorem exists_unipotentOn_fittingKernel_of_baseChange {F : Type*} [Field F] [Algebra k F]
    [CharZero F] [IsAlgClosed F] (hρ : ∀ g ∈ K, NoTorsionEigenvalues ((ρ g).baseChange F)) :
    ∃ b ∈ K, UnipotentOn ρ K (fittingKernel (ρ b)) :=
  exists_unipotentOn_fittingKernel fun g hg _ hn _ hx =>
    fixed_of_noTorsion_baseChange (hρ g hg) hn hx

end Genericity

end SmoothDynamics.RankOne
