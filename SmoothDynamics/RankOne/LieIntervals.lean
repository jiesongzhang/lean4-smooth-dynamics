/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.ModularLattice

/-!
# Lie algebras of slope intervals

An additive weight and a positive additive mass give a real slope on each homogeneous
space. A nonzero bracket has slope strictly between the two input slopes unless they
coincide. Consequently each interval spans a subalgebra, and deleting either endpoint
gives an ideal in that subalgebra. Only the construction of the endpoint retraction
requires a direct sum. The argument takes place entirely in the Lie algebra.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

/-- Strict interpolation, with the common value allowed for equal slopes. -/
def SlopeBetween (a b z : ℝ) : Prop :=
  (a = b ∧ z = a) ∨ (a < z ∧ z < b) ∨ (b < z ∧ z < a)

private theorem strict_average {a b z m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hz : (m + n) * z = m * a + n * b) (hab : a < b) : a < z ∧ z < b := by
  constructor
  · refine lt_of_mul_lt_mul_left ?_ (add_pos hm hn).le
    rw [hz, add_mul]
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hab hn)
  · refine lt_of_mul_lt_mul_left ?_ (add_pos hm hn).le
    rw [hz, add_mul]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab hm) le_rfl

/-- Both masses must be positive for strict interpolation. -/
theorem slopeBetween_weighted {a b z m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hz : (m + n) * z = m * a + n * b) : SlopeBetween a b z := by
  rcases lt_trichotomy a b with h | h | h
  · exact Or.inr (Or.inl (strict_average hm hn hz h))
  · refine Or.inl ⟨h, mul_left_cancel₀ (add_pos hm hn).ne' ?_⟩
    rw [hz, add_mul, h]
  · refine Or.inr (Or.inr (strict_average hn hm ?_ h))
    rw [add_comm n m, hz, add_comm (m * a) (n * b)]

/-- The slope of a sum of weights is their mass-weighted average. -/
theorem slopeBetween_ratio (x y : ℝ) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    SlopeBetween (x / m) (y / n) ((x + y) / (m + n)) := by
  apply slopeBetween_weighted hm hn
  rw [mul_div_cancel₀ _ (add_pos hm hn).ne', mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hn.ne']

/-- Interpolating two members of an interval stays in the interval. -/
theorem SlopeBetween.mem {a b z : ℝ} {I : Set ℝ} (h : SlopeBetween a b z)
    (hI : Set.OrdConnected I) (ha : a ∈ I) (hb : b ∈ I) : z ∈ I := by
  rcases h with ⟨_, h⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [h]
    exact ha
  · exact hI.out ha hb ⟨hl.le, hr.le⟩
  · exact hI.out hb ha ⟨hl.le, hr.le⟩

/-- A bracket at an extreme slope can only arise from two inputs at that slope. -/
theorem SlopeBetween.ne_endpoint {a b z e : ℝ} {I : Set ℝ} (h : SlopeBetween a b z)
    (he : IsLeast I e ∨ IsGreatest I e) (ha : a ∈ I) (hb : b ∈ I) (hne : b ≠ e) :
    z ≠ e := by
  intro hze
  subst z
  rcases h with ⟨hab, hea⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact hne (hea.trans hab).symm
  · rcases he with he | he
    · exact (not_lt_of_ge (he.2 ha)) hl
    · exact (not_lt_of_ge (he.2 hb)) hr
  · rcases he with he | he
    · exact (not_lt_of_ge (he.2 hb)) hl
    · exact (not_lt_of_ge (he.2 ha)) hr

/-- Homogeneous subspaces indexed before grouping by slope. Different indices may
have the same slope. Neither independence nor exhaustivity is assumed. -/
structure LieSlopes (ι L : Type*) [LieRing L] [LieAlgebra ℝ L] where
  piece : ι → Submodule ℝ L
  slope : ι → ℝ
  bracket : ∀ i j (x y : L), x ∈ piece i → y ∈ piece j →
    ⁅x, y⁆ = 0 ∨ ∃ k, SlopeBetween (slope i) (slope j) (slope k) ∧ ⁅x, y⁆ ∈ piece k

namespace LieSlopes

variable {ι L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Use the two evaluations of a weight as numerator and positive denominator. -/
noncomputable def ofWeights (U : ι → Submodule ℝ L) (v m : ι → ℝ) (hm : ∀ i, 0 < m i)
    (h : ∀ i j (x y : L), x ∈ U i → y ∈ U j →
      ⁅x, y⁆ = 0 ∨ ∃ k, v k = v i + v j ∧ m k = m i + m j ∧ ⁅x, y⁆ ∈ U k) :
    LieSlopes ι L where
  piece := U
  slope i := v i / m i
  bracket := by
    intro i j x y hx hy
    rcases h i j x y hx hy with hz | ⟨k, hv, hk, hxy⟩
    · exact Or.inl hz
    · refine Or.inr ⟨k, ?_, hxy⟩
      rw [hv, hk]
      exact slopeBetween_ratio _ _ (hm i) (hm j)

variable (D : LieSlopes ι L) {I J K : Set ℝ} {e : ℝ}

/-- Collect all homogeneous spaces whose slopes belong to the given set. -/
def space (I : Set ℝ) : Submodule ℝ L :=
  Submodule.span ℝ {x | ∃ i, D.slope i ∈ I ∧ x ∈ D.piece i}

theorem piece_le {i : ι} (hi : D.slope i ∈ I) : D.piece i ≤ D.space I := by
  intro x hx
  unfold space
  exact Submodule.subset_span ⟨i, hi, hx⟩

theorem space_mono (h : I ⊆ J) : D.space I ≤ D.space J := by
  unfold space
  apply Submodule.span_mono
  rintro x ⟨i, hi, hx⟩
  exact ⟨i, h hi, hx⟩

/-- Extend the bracket constraint from pairs of homogeneous vectors to their spans. -/
theorem lie_mem_space (h : ∀ a ∈ I, ∀ b ∈ J, ∀ z, SlopeBetween a b z → z ∈ K)
    {x y : L} (hx : x ∈ D.space I) (hy : y ∈ D.space J) : ⁅x, y⁆ ∈ D.space K := by
  unfold space at hx hy
  refine Submodule.span_induction₂ (R := ℝ) (M := L) (N := L)
    (p := fun x y _ _ ↦ ⁅x, y⁆ ∈ D.space K) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro u v ⟨i, hi, hu⟩ ⟨j, hj, hv⟩
    rcases D.bracket i j u v hu hv with hz | ⟨k, hk, hm⟩
    · rw [hz]
      exact (D.space K).zero_mem
    · exact D.piece_le (i := k) (h _ hi _ hj _ hk) hm
  · intro u _
    rw [zero_lie]
    exact (D.space K).zero_mem
  · intro u _
    rw [lie_zero]
    exact (D.space K).zero_mem
  · intro u v w _ _ _ hu hv
    rw [add_lie]
    exact (D.space K).add_mem hu hv
  · intro u v w _ _ _ hv hw
    rw [lie_add]
    exact (D.space K).add_mem hv hw
  · intro r u v _ _ hu
    rw [smul_lie]
    exact (D.space K).smul_mem r hu
  · intro r u v _ _ hv
    rw [lie_smul]
    exact (D.space K).smul_mem r hv

theorem lie_mem_interval (hI : Set.OrdConnected I) {x y : L}
    (hx : x ∈ D.space I) (hy : y ∈ D.space I) : ⁅x, y⁆ ∈ D.space I :=
  D.lie_mem_space (fun _ ha _ hb _ h ↦ h.mem hI ha hb) hx hy

theorem lie_mem_deleted (hI : Set.OrdConnected I) (he : IsLeast I e ∨ IsGreatest I e)
    {x y : L} (hx : x ∈ D.space I) (hy : y ∈ D.space (I \ {e})) :
    ⁅x, y⁆ ∈ D.space (I \ {e}) := by
  refine D.lie_mem_space ?_ hx hy
  intro a ha b hb z h
  exact ⟨h.mem hI ha hb.1, h.ne_endpoint he ha hb.1 hb.2⟩

/-- The Lie subalgebra supported on a slope interval. -/
def interval (hI : Set.OrdConnected I) : LieSubalgebra ℝ L :=
  { D.space I with lie_mem' := fun hx hy ↦ D.lie_mem_interval hI hx hy }

/-- Removing either endpoint gives an ideal relative to the interval. -/
def deletedIdeal (hI : Set.OrdConnected I) (he : IsLeast I e ∨ IsGreatest I e) :
    LieIdeal ℝ (D.interval hI) :=
  { (D.space (I \ {e})).comap (D.interval hI).incl.toLinearMap with
    lie_mem := fun {x y} hy ↦ D.lie_mem_deleted hI he (x := x.val) (y := y.val) x.property hy }

theorem mem_deletedIdeal (hI : Set.OrdConnected I) (he : IsLeast I e ∨ IsGreatest I e)
    (x : D.interval hI) : x ∈ D.deletedIdeal hI he ↔ x.val ∈ D.space (I \ {e}) :=
  Iff.rfl

theorem space_eq_sup (he : e ∈ I) : D.space I = D.space {e} ⊔ D.space (I \ {e}) := by
  refine le_antisymm ?_ (sup_le (D.space_mono (Set.singleton_subset_iff.mpr he))
    (D.space_mono (I := I \ {e}) (fun _ hx ↦ hx.1)))
  unfold space
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i, hi, hx⟩
  by_cases h : D.slope i = e
  · exact Submodule.mem_sup_left (D.piece_le (I := {e}) (i := i) h hx)
  · exact Submodule.mem_sup_right (D.piece_le (I := I \ {e}) (i := i) ⟨hi, h⟩ hx)

variable {P : L →ₗ[ℝ] L}

/-- The endpoint and the remainder can be read from any compatible ambient projection. -/
theorem projection_parts (he : e ∈ I) (hfix : ∀ x ∈ D.space {e}, P x = x)
    (hker : D.space (I \ {e}) ≤ LinearMap.ker P) {x : L} (hx : x ∈ D.space I) :
    P x ∈ D.space {e} ∧ x - P x ∈ D.space (I \ {e}) := by
  rw [D.space_eq_sup he] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, hfix _ ha, LinearMap.mem_ker.mp (hker hb), add_zero, add_sub_cancel_left]
  exact ⟨ha, hb⟩

/-- The endpoint projection preserves brackets on the interval. -/
theorem projection_lie (hI : Set.OrdConnected I) (he : IsLeast I e ∨ IsGreatest I e)
    (hfix : ∀ x ∈ D.space {e}, P x = x) (hker : D.space (I \ {e}) ≤ LinearMap.ker P)
    {x y : L} (hx : x ∈ D.space I) (hy : y ∈ D.space I) : P ⁅x, y⁆ = ⁅P x, P y⁆ := by
  have he' : e ∈ I := he.elim (fun h ↦ h.1) (fun h ↦ h.1)
  obtain ⟨hpx, hx'⟩ := D.projection_parts he' hfix hker hx
  obtain ⟨hpy, hy'⟩ := D.projection_parts he' hfix hker hy
  have hpy' : P y ∈ D.space I := D.space_mono (Set.singleton_subset_iff.mpr he') hpy
  have h₁ := LinearMap.mem_ker.mp (hker (D.lie_mem_deleted hI he hx hy'))
  have hm := (D.space (I \ {e})).neg_mem (D.lie_mem_deleted hI he hpy' hx')
  rw [lie_skew] at hm
  have h₂ := LinearMap.mem_ker.mp (hker hm)
  rw [lie_sub, map_sub, sub_eq_zero] at h₁
  rw [sub_lie, map_sub, sub_eq_zero] at h₂
  exact h₁.trans (h₂.trans (hfix _ (D.lie_mem_interval Set.ordConnected_singleton hpx hpy)))

/-- A direct sum at the endpoint gives a Lie retraction with the deleted ideal as kernel. -/
theorem exists_retraction (hI : Set.OrdConnected I) (he : IsLeast I e ∨ IsGreatest I e)
    (hd : Disjoint (D.space {e}) (D.space (I \ {e}))) :
    ∃ p : D.interval hI →ₗ⁅ℝ⁆ D.interval (Set.ordConnected_singleton (a := e)),
      Function.Surjective p ∧ p.ker = D.deletedIdeal hI he ∧
      ∀ x : D.interval hI, x.val ∈ D.space {e} → (p x).val = x.val := by
  obtain ⟨Q, hQ, hcomp⟩ := hd.symm.exists_isCompl
  let P := (D.space {e}).projection Q hcomp.symm
  have hker : D.space (I \ {e}) ≤ LinearMap.ker P := by
    rw [show LinearMap.ker P = Q from Submodule.ker_projection hcomp.symm]
    exact hQ
  have hfix : ∀ v ∈ D.space {e}, P v = v :=
    fun _ hv ↦ Submodule.projection_apply_of_mem_left hcomp.symm hv
  have he' : e ∈ I := he.elim (fun h ↦ h.1) (fun h ↦ h.1)
  let p : D.interval hI →ₗ⁅ℝ⁆ D.interval (Set.ordConnected_singleton (a := e)) :=
    { toFun := fun x ↦ ⟨P x.val, (D.projection_parts he' hfix hker (x := x.val) x.property).1⟩
      map_add' := fun x y ↦ Subtype.ext (map_add P x.val y.val)
      map_smul' := fun a x ↦ Subtype.ext (map_smul P a x.val)
      map_lie' := fun {x y} ↦ Subtype.ext (D.projection_lie hI he hfix hker
        (x := x.val) (y := y.val) x.property y.property) }
  refine ⟨p, ?_, ?_, fun x hx ↦ hfix _ hx⟩
  · intro y
    have hy : y.val ∈ D.space {e} := y.property
    have hy' := D.space_mono (Set.singleton_subset_iff.mpr he') hy
    exact ⟨⟨y.val, hy'⟩, Subtype.ext (hfix _ hy)⟩
  apply LieSubmodule.ext
  intro x
  rw [LieHom.mem_ker, D.mem_deletedIdeal]
  constructor
  · intro hx
    have hp : P x.val = 0 := congrArg Subtype.val hx
    have hb := (D.projection_parts he' hfix hker (x := x.val) x.property).2
    rwa [hp, sub_zero] at hb
  · intro hx
    exact Subtype.ext (LinearMap.mem_ker.mp (hker hx))

end LieSlopes

end SmoothDynamics.RankOne
