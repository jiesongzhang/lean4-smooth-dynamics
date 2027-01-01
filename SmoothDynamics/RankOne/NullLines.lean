/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A vanishing argument for continuous invariants

On a compact space with a right action of a nilpotent Lie group, consider
the uniform displacement of a continuous observable by translation by
the exponential of a vector. First remove the largest connected normal
subgroup fixing the observable. There are then no central null lines.
A shear argument excludes all remaining null lines and hence excludes
every nonidentity unipotent automorphism preserving the displacement.

This file proves the linear and Lie algebra statements. Identifying the
displacement on the quotient, and the conjugation identity for the Lie
group exponential, are separate geometric inputs.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SmoothDynamics.RankOne

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : E → ℝ}

/-- The observable has zero displacement along the entire line. -/
def NullLine (p : E → ℝ) (z : E) : Prop :=
  ∀ t : ℝ, p (t • z) = p 0

/-- Iterating a shear increases only the second coordinate. -/
theorem shear_iterate {y z : E}
    (h : ∀ a b : ℝ, p (a • y + (b + a) • z) = p (a • y + b • z))
    (a : ℝ) (n : ℕ) : p (a • y + ((n : ℝ) * a) • z) = p (a • y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Rescale the initial displacement by the reciprocal of the number of
iterates. The limiting displacement is any prescribed multiple of z. -/
theorem nullLine_of_shear (hc : Continuous p) {y z : E}
    (h : ∀ a b : ℝ, p (a • y + (b + a) • z) = p (a • y + b • z)) :
    NullLine p z := by
  intro t
  have ht : Tendsto (fun n : ℕ ↦ (t / (n : ℝ)) • y) atTop (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_const_div_atTop_nhds_zero_nat t).smul_const y
  have hs : Tendsto (fun n : ℕ ↦ (t / (n : ℝ)) • y + t • z) atTop (𝓝 (t • z)) := by
    simpa only [zero_add] using ht.add_const (t • z)
  have he : ∀ᶠ n : ℕ in atTop, p ((t / (n : ℝ)) • y + t • z) = p ((t / (n : ℝ)) • y) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hi := shear_iterate h (t / (n : ℝ)) n
    rwa [mul_div_cancel₀ _ hn'] at hi
  have hl : Tendsto (fun n : ℕ ↦ p ((t / (n : ℝ)) • y)) atTop (𝓝 (p (t • z))) :=
    ((hc.tendsto _).comp hs).congr' he
  exact tendsto_nhds_unique hl ((hc.tendsto _).comp ht)

/-- The second vector of a Jordan chain of length two produces a null
direction. Invariance is only needed on the corresponding plane. -/
theorem nullLine_of_increment (hc : Continuous p) (D : Module.End ℝ E)
    (h : ∀ x, D (D x) = 0 → p (x + D x) = p x) (y : E) (hy : D (D y) = 0) :
    NullLine p (D y) := by
  apply nullLine_of_shear (y := y) hc
  intro a b
  have h₁ : D (a • y + b • D y) = a • D y := by
    rw [map_add, map_smul, map_smul, hy, smul_zero, add_zero]
  have h₂ : D (D (a • y + b • D y)) = 0 := by
    rw [h₁, map_smul, hy, smul_zero]
  rw [add_smul, ← add_assoc, ← h₁]
  exact h _ h₂

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
private theorem nilpotent_zero_of_step (D : Module.End ℝ E)
    (hn : IsNilpotent D) (hstep : ∀ x, D (D x) = 0 → D x = 0) (x : E) :
    D x = 0 := by
  have hpow (n : ℕ) (x : E) (hx : (D ^ n) x = 0) : D x = 0 := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero] at hx
      change x = 0 at hx
      rw [hx, map_zero]
    | succ n ih =>
      apply hstep
      apply ih
      rw [pow_succ] at hx
      exact hx
  obtain ⟨n, hn⟩ := hn
  exact hpow n x (by rw [hn, LinearMap.zero_apply])

/-- Without null lines, every unipotent operator preserving p is the
identity. The powers in the nilpotence assumption are ordinary powers of
linear endomorphisms. -/
theorem unipotent_eq_one_of_no_nullLine (hc : Continuous p)
    (hz : ∀ z, NullLine p z → z = 0)
    (T : Module.End ℝ E) (hn : IsNilpotent (T - 1)) (ht : ∀ x, p (T x) = p x) :
    T = 1 := by
  let D := T - 1
  have hd (x : E) (_ : D (D x) = 0) : p (x + D x) = p x := by
    change p (x + (T x - x)) = p x
    rw [add_comm, sub_add_cancel, ht]
  have hstep (x : E) (hx : D (D x) = 0) : D x = 0 :=
    hz _ (nullLine_of_increment hc D hd x hx)
  apply sub_eq_zero.mp
  exact LinearMap.ext (nilpotent_zero_of_step D hn hstep)

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieModule.IsNilpotent L L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    {d : L → ℝ}

/-- If null directions act by conjugation without changing displacement,
the absence of central null lines excludes all null lines. The required
conjugation formula is only for two-step orbits of the adjoint map. -/
theorem no_nullLine_of_no_central (hc : Continuous d)
    (hcenter : ∀ z, NullLine d z → (∀ y : L, ⁅z, y⁆ = 0) → z = 0)
    (hconj : ∀ z, NullLine d z → ∀ y, ⁅z, ⁅z, y⁆⁆ = 0 → d (y + ⁅z, y⁆) = d y)
    (z : L) (hz : NullLine d z) : z = 0 := by
  have hnil : LieModule.IsNilpotent L L := inferInstance
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top ℝ).mp hnil
  have hx : z ∈ (⊥ : LieSubmodule ℝ L L).ucs k := by rw [hk]; exact LieSubmodule.mem_top _
  clear hk
  induction k generalizing z with
  | zero =>
    rw [LieSubmodule.ucs_zero, LieSubmodule.mem_bot] at hx
    exact hx
  | succ k ih =>
    rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at hx
    apply hcenter z hz
    let D := LieModule.toEnd ℝ L L z
    have hd : IsNilpotent D := LieModule.isNilpotent_toEnd_of_isNilpotent ℝ L L z
    refine nilpotent_zero_of_step D hd (fun y hy ↦ ?_)
    have hline := nullLine_of_increment hc D (hconj z hz) y hy
    have hm : D y ∈ (⊥ : LieSubmodule ℝ L L).ucs k := by
      change ⁅z, y⁆ ∈ (⊥ : LieSubmodule ℝ L L).ucs k
      rw [← lie_skew]
      exact neg_mem (hx y)
    exact ih (D y) hline hm

/-- In the quotient by the connected normal core, the displacement of
a translation-invariant direction is detected on the center. Thus a
unipotent symmetry of the displacement acts trivially there. -/
theorem unipotent_eq_one_of_no_central (hc : Continuous d)
    (hcenter : ∀ z, NullLine d z → (∀ y : L, ⁅z, y⁆ = 0) → z = 0)
    (hconj : ∀ z, NullLine d z → ∀ y, ⁅z, ⁅z, y⁆⁆ = 0 → d (y + ⁅z, y⁆) = d y)
    (T : Module.End ℝ L) (hn : IsNilpotent (T - 1)) (ht : ∀ x, d (T x) = d x) :
    T = 1 :=
  unipotent_eq_one_of_no_nullLine hc (no_nullLine_of_no_central hc hcenter hconj) T hn ht

section Modulo

/-!
## The ideal of null directions

We now work in the original Lie algebra. This avoids constructing a topological
vector space structure on the quotient by the unknown stabilizer. The two
compatibility statements below come from addition and conjugation in exponential
coordinates modulo an ideal.
-/

variable {V : Type*} [LieRing V] [LieAlgebra ℝ V] {p : V → ℝ}

/-- An ideal on which the displacement vanishes. -/
def NullIdeal (p : V → ℝ) (I : LieIdeal ℝ V) : Prop :=
  ∀ x ∈ I, p x = p 0

/-- A maximal null ideal exists without assuming the set of null vectors
is closed under addition. -/
theorem exists_maximal_nullIdeal [FiniteDimensional ℝ V] (p : V → ℝ) :
    ∃ I : LieIdeal ℝ V, NullIdeal p I ∧
      ∀ J : LieIdeal ℝ V, NullIdeal p J → I ≤ J → J ≤ I := by
  classical
  let P (n : ℕ) : Prop := ∃ I : LieIdeal ℝ V, NullIdeal p I ∧
    Module.finrank ℝ I.toSubmodule = n
  have hbot : NullIdeal p ⊥ := by
    intro x hx
    rw [LieSubmodule.mem_bot] at hx
    rw [hx]
  have h0 : P (Module.finrank ℝ (⊥ : LieIdeal ℝ V).toSubmodule) := ⟨⊥, hbot, rfl⟩
  obtain ⟨I, hi, hd⟩ := Nat.findGreatest_spec (Submodule.finrank_le _) h0
  refine ⟨I, hi, ?_⟩
  intro J hj hij
  have hd' : Module.finrank ℝ J.toSubmodule ≤ Module.finrank ℝ I.toSubmodule := by
    rw [hd]
    exact Nat.le_findGreatest J.toSubmodule.finrank_le ⟨J, hj, rfl⟩
  have hle : I.toSubmodule ≤ J.toSubmodule := hij
  exact (Submodule.eq_of_le_of_finrank_le hle hd').ge

/-- A null line central modulo a maximal null ideal already lies in that ideal. -/
theorem mem_of_nullLine_central {I : LieIdeal ℝ V}
    (hm : ∀ J : LieIdeal ℝ V, NullIdeal p J → I ≤ J → J ≤ I)
    (hp : ∀ y z : V, z ∈ I → p (y + z) = p y)
    {v : V} (hv : NullLine p v) (hc : ∀ x : V, ⁅x, v⁆ ∈ I) : v ∈ I := by
  let J : LieIdeal ℝ V :=
    { (Submodule.span ℝ {v} ⊔ I.toSubmodule) with
      lie_mem := by
        intro x y hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp ha
        rw [lie_add, lie_smul]
        apply Submodule.mem_sup_right
        exact I.toSubmodule.add_mem (I.toSubmodule.smul_mem t (hc x)) (I.lie_mem hb) }
  have hj : NullIdeal p J := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact (hp _ _ hb).trans (hv t)
  apply hm J hj
  · exact (le_sup_right : I.toSubmodule ≤ Submodule.span ℝ {v} ⊔ I.toSubmodule)
  · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)

variable {I : LieIdeal ℝ V}
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- A shear modulo an invisible ideal also produces a null line upstairs. -/
theorem nullLine_of_increment_mod (hc : Continuous p)
    (hp : ∀ y z : V, z ∈ I → p (y + z) = p y)
    (D : Module.End ℝ V) (hs : ∀ y ∈ I, D y ∈ I)
    (h : ∀ y, D (D y) ∈ I → p (y + D y) = p y) (y : V) (hy : D (D y) ∈ I) :
    NullLine p (D y) := by
  apply nullLine_of_shear (y := y) hc
  intro a b
  have h₁ : D (a • y + b • D y) = a • D y + b • D (D y) := by
    rw [map_add, map_smul, map_smul]
  have h₂ : D (D (a • y + b • D y)) ∈ I := by
    rw [h₁, map_add, map_smul, map_smul]
    exact I.toSubmodule.add_mem (I.toSubmodule.smul_mem a hy)
      (I.toSubmodule.smul_mem b (hs _ hy))
  have h₃ := h _ h₂
  rw [h₁, ← add_assoc, hp _ _ (I.toSubmodule.smul_mem b hy)] at h₃
  rwa [add_smul, ← add_assoc]

/- Iteration down a nilpotent chain, modulo an invariant ideal. -/
omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
private theorem step_mem_of_power_mem (D : Module.End ℝ V)
    (hs : ∀ y ∈ I, D y ∈ I) (hstep : ∀ y, D (D y) ∈ I → D y ∈ I)
    (n : ℕ) (x : V) (hx : (D ^ n) x ∈ I) : D x ∈ I := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hx
    exact hs _ hx
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp] at hx
    exact hstep x (ih _ hx)

/-- The null lines form a Lie ideal. The input identities concern only
translations by a vector in a null ideal and inner automorphisms with a
two-step orbit modulo such an ideal. -/
theorem exists_nullLine_ideal [FiniteDimensional ℝ V] [LieModule.IsNilpotent V V]
    (hc : Continuous p)
    (hadd : ∀ J : LieIdeal ℝ V, NullIdeal p J → ∀ y z : V, z ∈ J → p (y + z) = p y)
    (hconj : ∀ J : LieIdeal ℝ V, NullIdeal p J → ∀ z, NullLine p z →
      ∀ y : V, ⁅z, ⁅z, y⁆⁆ ∈ J → p (y + ⁅z, y⁆) = p y) :
    ∃ J : LieIdeal ℝ V, (∀ z : V, z ∈ J ↔ NullLine p z) ∧
      ∀ y z : V, z ∈ J → p (y + z) = p y := by
  obtain ⟨J, hj, hm⟩ := exists_maximal_nullIdeal p
  have hp := hadd J hj
  refine ⟨J, ?_, hp⟩
  intro z
  refine ⟨fun hz t ↦ hj _ (J.toSubmodule.smul_mem t hz), ?_⟩
  intro hz
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top ℝ).mp
    (inferInstance : LieModule.IsNilpotent V V)
  have hx : z ∈ (⊥ : LieSubmodule ℝ V V).ucs k := by rw [hk]; exact LieSubmodule.mem_top _
  clear hk
  induction k generalizing z with
  | zero =>
    rw [LieSubmodule.ucs_zero, LieSubmodule.mem_bot] at hx
    rw [hx]
    exact J.zero_mem
  | succ k ih =>
    rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at hx
    apply mem_of_nullLine_central hm hp hz
    intro y
    let D := LieModule.toEnd ℝ V V z
    have hs : ∀ v ∈ J, D v ∈ J := fun _ hv ↦ J.lie_mem hv
    have hd : IsNilpotent D := LieModule.isNilpotent_toEnd_of_isNilpotent ℝ V V z
    obtain ⟨n, hn⟩ := hd
    rw [← lie_skew]
    apply neg_mem
    refine step_mem_of_power_mem D hs (fun w hw ↦ ?_) n y ?_
    · have hline := nullLine_of_increment_mod hc hp D hs (hconj J hj z hz) w hw
      have hmem : D w ∈ (⊥ : LieSubmodule ℝ V V).ucs k := by
        change ⁅z, w⁆ ∈ (⊥ : LieSubmodule ℝ V V).ucs k
        rw [← lie_skew]
        exact neg_mem (hx w)
      exact ih (D w) hline hmem
    · rw [hn, LinearMap.zero_apply]
      exact J.zero_mem

/-- Every generalized fixed vector is fixed modulo the null ideal. The
hypothesis on the iterate is needed only at this vector. -/
theorem displacement_mem_nullIdeal (hc : Continuous p)
    (hi : ∀ z, z ∈ I ↔ NullLine p z) (hp : ∀ y z : V, z ∈ I → p (y + z) = p y)
    (T : Module.End ℝ V) (ht : ∀ y, p (T y) = p y) (n : ℕ) (x : V)
    (hx : ((T - 1) ^ n) x ∈ I) : T x - x ∈ I := by
  let D := T - 1
  have hs (y : V) (hy : y ∈ I) : D y ∈ I := by
    apply I.toSubmodule.sub_mem _ hy
    apply (hi _).mpr
    intro t
    rw [← map_smul, ht]
    exact (hi y).mp hy t
  have hd (y : V) (_ : D (D y) ∈ I) : p (y + D y) = p y := by
    change p (y + (T y - y)) = p y
    rw [add_comm, sub_add_cancel, ht]
  exact step_mem_of_power_mem D hs
    (fun y hy ↦ (hi _).mpr (nullLine_of_increment_mod hc hp D hs hd y hy)) n x hx

end Modulo

end SmoothDynamics.RankOne
