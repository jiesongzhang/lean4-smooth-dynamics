/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Generic
public import Mathlib.Algebra.Group.Torsion

/-!
# Avoiding exceptional weights

A single direction can serve the algebraic Fitting test and avoid a given
finite family of proper weight kernels. This is the simultaneous choice
made in Section 4 of *Rank-one factors and global rigidity of Anosov actions*.
The kernels can be replaced by any subgroups saturated in the given subgroup.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

section Avoidance

variable {Γ ι : Type*} [CommGroup Γ] {K : Subgroup Γ}

private theorem eventually_avoids_of_pow {H : Subgroup Γ} {b g : Γ}
    (hs : ∀ n : ℕ, 0 < n → g ^ n ∈ H → g ∈ H) (hout : b ∉ H ∨ g ∉ H) :
    ∃ N : ℕ, ∀ n, N ≤ n → b * g ^ n ∉ H := by
  by_cases hex : ∃ m : ℕ, b * g ^ m ∈ H
  · obtain ⟨m, hm⟩ := hex
    refine ⟨m + 1, ?_⟩
    intro n hn hmem
    have hmn : m < n := hn
    have hpow : g ^ (n - m) ∈ H := by
      apply (H.mul_mem_cancel_left hm).mp
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmn.le]
      exact hmem
    have hg' := hs _ (Nat.sub_pos_of_lt hmn) hpow
    have hb := (H.mul_mem_cancel_right (H.pow_mem hg' m)).mp hm
    exact hout.elim (fun h => h hb) (fun h => h hg')
  · exact ⟨0, fun n _ h => hex ⟨n, h⟩⟩

/-- If the progression starts outside a saturated subgroup or moves in a
direction outside it, at most one of its terms is in that subgroup. -/
theorem eventually_avoids_saturated {H : Subgroup Γ}
    (hs : ∀ g ∈ K, ∀ n : ℕ, 0 < n → g ^ n ∈ H → g ∈ H)
    {b g : Γ} (hg : g ∈ K) (hout : b ∉ H ∨ g ∉ H) :
    ∃ N : ℕ, ∀ n, N ≤ n → b * g ^ n ∉ H :=
  eventually_avoids_of_pow (hs g hg) hout

private theorem uniform_avoidance (s : Finset ι) (H : ι → Subgroup Γ)
    {b g : Γ} (hs : ∀ i ∈ s, ∃ N : ℕ, ∀ n, N ≤ n → b * g ^ n ∉ H i) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ i ∈ s, b * g ^ n ∉ H i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨M, hM⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    obtain ⟨N, hN⟩ := hs i (Finset.mem_insert_self _ _)
    refine ⟨max M N, ?_⟩
    intro n hn j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hN _ ((le_max_right _ _).trans hn)
    · exact hM _ ((le_max_left _ _).trans hn) _ hj'

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Γ →* Module.End k V}

/-- Algebraic genericity can be achieved while avoiding each subgroup
in a finite family, as long as it cuts K in a proper saturated subgroup. -/
theorem exists_unipotentOn_avoiding
    (hf : ∀ g ∈ K, ∀ d : ℕ, 0 < d → ∀ x : V, (ρ g ^ d) x = x → ρ g x = x)
    (s : Finset ι) (H : ι → Subgroup Γ)
    (hs : ∀ i ∈ s, ∀ g ∈ K, ∀ n : ℕ, 0 < n → g ^ n ∈ H i → g ∈ H i)
    (hp : ∀ i ∈ s, ∃ g ∈ K, g ∉ H i) :
    ∃ b ∈ K, UnipotentOn ρ K (fittingKernel (ρ b)) ∧ ∀ i ∈ s, b ∉ H i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨b, hb, hu⟩ := exists_unipotentOn_fittingKernel hf
    exact ⟨b, hb, hu, by simp⟩
  | insert i s _ ih =>
    obtain ⟨b, hb, hu, hout⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    obtain ⟨g, hg, hg'⟩ := hp i (Finset.mem_insert_self _ _)
    have hmove (j : ι) (hj : j ∈ insert i s) : b ∉ H j ∨ g ∉ H j := by
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Or.inr hg'
      · exact Or.inl (hout j hj')
    obtain ⟨M, hM⟩ := uniform_avoidance (insert i s) H (fun j hj =>
      eventually_avoids_saturated (hs j hj) hg (hmove j hj))
    obtain ⟨N, hN⟩ := eventually_fittingKernel_le_inf (hf g hg) b
    let n := max M N
    refine ⟨b * g ^ n, K.mul_mem hb (K.pow_mem hg n), ?_, hM n (le_max_left _ _)⟩
    intro t ht x hx
    exact hu t ht x ((hN n (le_max_right _ _) hx).1)

end Avoidance

section Weights

variable {k Γ V ι A : Type*} [Field k] [CommGroup Γ] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Group A] {ρ : Γ →* Module.End k V} {K : Subgroup Γ}

/-- Choose a Fitting direction detecting every nontrivial weight in a
specified finite list. Torsion is excluded only on the relevant subgroup. -/
theorem exists_generic_for_weights
    (hf : ∀ g ∈ K, ∀ d : ℕ, 0 < d → ∀ x : V, (ρ g ^ d) x = x → ρ g x = x)
    (s : Finset ι) (χ : ι → Γ →* A)
    (hw : ∀ i ∈ s, ∀ g ∈ K, ∀ d : ℕ, 0 < d → χ i g ^ d = 1 → χ i g = 1) :
    ∃ b ∈ K, UnipotentOn ρ K (fittingKernel (ρ b)) ∧
      ∀ i ∈ s, χ i b = 1 → ∀ g ∈ K, χ i g = 1 := by
  classical
  let t := s.filter (fun i => ∃ g ∈ K, χ i g ≠ 1)
  have hs (i : ι) (hi : i ∈ t) (g : Γ) (hg : g ∈ K) (n : ℕ) (hn : 0 < n)
      (he : g ^ n ∈ (χ i).ker) : g ∈ (χ i).ker := by
    rw [MonoidHom.mem_ker, map_pow] at he
    exact MonoidHom.mem_ker.mpr (hw i (Finset.mem_filter.mp hi).1 g hg n hn he)
  have hp (i : ι) (hi : i ∈ t) : ∃ g ∈ K, g ∉ (χ i).ker := by
    obtain ⟨g, hg, hne⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨g, hg, fun h => hne (MonoidHom.mem_ker.mp h)⟩
  obtain ⟨b, hb, hu, hout⟩ := exists_unipotentOn_avoiding hf t (fun i => (χ i).ker) hs hp
  refine ⟨b, hb, hu, ?_⟩
  intro i hi hbi g hg
  by_contra hgi
  have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, g, hg, hgi⟩
  exact hout i hit (MonoidHom.mem_ker.mpr hbi)

/-- Combining the spectral test on a scalar extension with the avoidance of
all nontrivial weights valued in a torsion-free group. For real additive
weights one takes the multiplicative copy of the additive group of reals. -/
theorem exists_generic_for_weights_of_baseChange {F : Type*} [Field F] [Algebra k F]
    [CharZero F] [IsAlgClosed F] [IsMulTorsionFree A]
    (hρ : ∀ g ∈ K, NoTorsionEigenvalues ((ρ g).baseChange F))
    (s : Finset ι) (χ : ι → Γ →* A) :
    ∃ b ∈ K, UnipotentOn ρ K (fittingKernel (ρ b)) ∧
      ∀ i ∈ s, χ i b = 1 → ∀ g ∈ K, χ i g = 1 :=
  exists_generic_for_weights
    (fun g hg _ hn _ hx => fixed_of_noTorsion_baseChange (hρ g hg) hn hx)
    s χ (fun _ _ _ _ _ hn => (pow_eq_one_iff_left hn.ne').mp)

/-- A generic direction sees every nontrivial weight in the list and
detects simultaneous unipotence on its generalized one-space. -/
def GenericDirection (ρ : Γ →* Module.End k V) (K : Subgroup Γ)
    (s : Finset ι) (χ : ι → Γ →* A) (b : Γ) : Prop :=
  b ∈ K ∧ UnipotentOn ρ K (fittingKernel (ρ b)) ∧
    ∀ i ∈ s, χ i b = 1 → ∀ g ∈ K, χ i g = 1

variable {s : Finset ι} {χ : ι → Γ →* A}

/-- A fixed translate of a progression in a generic direction stays
generic after finitely many terms. -/
theorem GenericDirection.eventually_mul_pow {b g : Γ}
    (hb : GenericDirection ρ K s χ b)
    (hf : ∀ d : ℕ, 0 < d → ∀ x : V, (ρ b ^ d) x = x → ρ b x = x)
    (hw : ∀ i ∈ s, ∀ d : ℕ, 0 < d → χ i b ^ d = 1 → χ i b = 1) (hg : g ∈ K) :
    ∃ N : ℕ, ∀ n, N ≤ n → GenericDirection ρ K s χ (g * b ^ n) := by
  classical
  let t := s.filter (fun i => χ i b ≠ 1)
  have hmove (i : ι) (hi : i ∈ t) :
      ∃ N : ℕ, ∀ n, N ≤ n → g * b ^ n ∉ (χ i).ker := by
    obtain ⟨hi', hne⟩ := Finset.mem_filter.mp hi
    apply eventually_avoids_of_pow _ (Or.inr hne)
    intro d hd h
    rw [MonoidHom.mem_ker, map_pow] at h
    exact MonoidHom.mem_ker.mpr (hw i hi' d hd h)
  obtain ⟨M, hM⟩ := uniform_avoidance t (fun i ↦ (χ i).ker) hmove
  obtain ⟨N, hN⟩ := eventually_fittingKernel_le_inf hf g
  refine ⟨max M N, ?_⟩
  intro n hn
  refine ⟨K.mul_mem hg (K.pow_mem hb.1 n), ?_, ?_⟩
  · intro k hk x hx
    exact hb.2.1 k hk x ((hN n ((le_max_right _ _).trans hn) hx).2)
  · intro i hi hi'
    apply hb.2.2 i hi
    by_contra hne
    exact hM n ((le_max_left _ _).trans hn) i (Finset.mem_filter.mpr ⟨hi, hne⟩)
      (MonoidHom.mem_ker.mpr hi')

/-- Every element of the subgroup is a difference of generic directions. -/
theorem exists_generic_pair
    (hf : ∀ g ∈ K, ∀ d : ℕ, 0 < d → ∀ x : V, (ρ g ^ d) x = x → ρ g x = x)
    (s : Finset ι) (χ : ι → Γ →* A)
    (hw : ∀ i ∈ s, ∀ g ∈ K, ∀ d : ℕ, 0 < d → χ i g ^ d = 1 → χ i g = 1)
    {g : Γ} (hg : g ∈ K) :
    ∃ b, GenericDirection ρ K s χ b ∧ GenericDirection ρ K s χ (b * g) := by
  obtain ⟨b, hb⟩ : ∃ b, GenericDirection ρ K s χ b := exists_generic_for_weights hf s χ hw
  have h {t : Γ} (ht : t ∈ K) :=
    hb.eventually_mul_pow (hf b hb.1) (fun i hi ↦ hw i hi b hb.1) ht
  obtain ⟨M, hM⟩ := h K.one_mem
  obtain ⟨N, hN⟩ := h hg
  refine ⟨b ^ max M N, ?_, ?_⟩
  · simpa only [one_mul] using hM _ (le_max_left M N)
  · rw [mul_comm]
    exact hN _ (le_max_right M N)

/-- For an equivalence relation it suffices to identify each point with
its images under generic directions. Invariance of the relation itself
under the action is unnecessary. -/
theorem related_of_generic {X : Type*}
    (hf : ∀ g ∈ K, ∀ d : ℕ, 0 < d → ∀ x : V, (ρ g ^ d) x = x → ρ g x = x)
    (hw : ∀ i ∈ s, ∀ g ∈ K, ∀ d : ℕ, 0 < d → χ i g ^ d = 1 → χ i g = 1)
    (a : Γ →* Equiv.Perm X) {r : X → X → Prop} (hr : Equivalence r)
    (ha : ∀ b, GenericDirection ρ K s χ b → ∀ x, r x (a b x))
    (g : Γ) (hg : g ∈ K) (x : X) : r x (a g x) := by
  obtain ⟨b, hb, hbg⟩ := exists_generic_pair hf s χ hw hg
  have h := ha _ hbg x
  rw [map_mul, Equiv.Perm.mul_apply] at h
  exact hr.trans h (hr.symm (ha b hb (a g x)))

end Weights

end SmoothDynamics.RankOne
