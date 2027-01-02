/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseCriterion
public import SmoothDynamics.RankOne.CoarseWeights
public import SmoothDynamics.RankOne.CoarseSlopes
public import SmoothDynamics.RankOne.ExpansivePeriod
import Mathlib.Tactic.Linarith

/-!
# Wall elements from the action of the original lattice

Round a separating ray inside the stabilizer of a periodic point.
The stabilizer and the rounding constant can depend on that point.
All operator estimates come from the weights on the full summand.
-/

@[expose] public section

open Function Set Multiplicative
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

universe u

variable {M E H Z : Type*} {J Y : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : M → Y} {p : M → J → M} {N k : ℕ} {D : Generator I e p Z N}
    [AddAction (Fin k → ℤ) M]

/-- Linear weights, ordered slopes, and the action in the full marking.
Only the original Anosov element is required to be expansive. -/
structure LatticeData (D : Generator I e p Z N) (k : ℕ) [AddAction (Fin k → ℤ) M] where
  α : (Fin k → ℤ) → M ≃ₘ⟮I, I⟯ M
  act : ∀ m x, α m x = m +ᵥ x
  A : Multiplicative (Fin k → ℤ) →* (Z ≃L[ℝ] Z)
  a : Fin k → ℤ
  source : ∀ x, D.F x = a +ᵥ x
  model : D.A = A (ofAdd a)
  expansive : ∃ ε, ExpansiveAt D.F.toEquiv ε
  acts : ∀ m, Acts D.marking p (fun x ↦ m +ᵥ x) (A (ofAdd m))
  preserves : ∀ m, D.flag.Preserved (A (ofAdd m))
  W : Fin N → Set ((Fin k → ℝ) →L[ℝ] ℝ)
  bound : WeightBound D.flag A W
  w : Fin k → ℝ
  slope : Fin N → ℝ
  ordered : StrictAnti slope
  negative : ∀ i, ∀ φ ∈ W i, φ (latticePoint a) < 0
  ratio : ∀ i, ∀ φ ∈ W i, φ w + slope i * φ (latticePoint a) = 0
  proportional : ∀ i, ∀ φ ∈ W i, ∀ ψ ∈ W i, ∃ t : ℝ, 0 < t ∧ ψ = t • φ

namespace LatticeData

variable (R : LatticeData D k)

include R in
theorem commutes (m : Fin k → ℤ) : Function.Commute (fun x ↦ m +ᵥ x) D.F := by
  intro x
  simp only [R.source, ← add_vadd, add_comm m R.a]

theorem commutes_model (m : Fin k → ℤ) : Function.Commute (R.A (ofAdd m)) D.A := by
  rw [R.model]
  have h : R.A (ofAdd m) * R.A (ofAdd R.a) = R.A (ofAdd R.a) * R.A (ofAdd m) := by
    rw [← map_mul R.A, ← map_mul R.A, mul_comm]
  exact fun z ↦ congrArg (fun T : Z ≃L[ℝ] Z ↦ T z) h

include R in
/-- No sequence, stabilizer index, or estimate depending on the
periodic center is an input to this result. -/
theorem wall [CompactSpace M] (i : Fin N) {x : M} (hx : x ∈ D.d) :
    Nonempty (D.WallElements i x) := by
  obtain ⟨v, c, hc, hz, ht⟩ := separating_ray R.W R.bound.finite
    (latticePoint R.a) R.w R.slope R.ordered R.negative R.ratio i
  obtain ⟨l, hl, hfix⟩ := D.cycles x hx
  obtain ⟨ε, hε⟩ := R.expansive
  have hf := ExpansiveAt.finite_orbit (g := D.F.toHomeomorph) hε
    (Fin k → ℤ) R.commutes hl (x := x) hfix
  obtain ⟨r, m, hr, hstab, hm⟩ := round_in_stabilizer x hf v
  refine ⟨⟨fun n ↦ R.A (ofAdd (m n)), fun n ↦ R.preserves (m n),
    fun n ↦ R.commutes_model (m n), fun n ↦ R.α (m n), ?_,
    R.bound.wall (v := v) (m := m) hr hm i hc hz ht⟩⟩
  intro n z
  rw [R.act]
  have hu := R.acts (m n) x z
  simpa only [hstab n] using hu

variable {g : M ≃ₘ⟮I, I⟯ M} (b : Fin k → ℤ) (hg : ∀ x, g x = b +ᵥ x)

/-- The element being tested acts on every original summand. -/
def test (R : LatticeData D k) (b : Fin k → ℤ) (hg : ∀ x, g x = b +ᵥ x) : D.Element g where
  T := R.A (ofAdd b)
  commutes := by
    intro x
    simp only [hg]
    exact (R.commutes b x).symm
  action := by
    intro x z
    simp only [hg]
    exact R.acts b x z
  preserves := R.preserves b

/-- Pick any weight on a slope. The common sign on this block
determines the time direction in the test. -/
theorem ray (i : Fin N) {φ : (Fin k → ℝ) →L[ℝ] ℝ} (hφ : φ ∈ R.W i)
    (hn : φ (latticePoint b) ≠ 0) : (R.test b hg).RayBound i (φ (latticePoint b)) := by
  let m := if φ (latticePoint b) < 0 then b else -b
  have hs : ∀ ψ ∈ R.W i, ψ (latticePoint m) < 0 := by
    intro ψ hψ
    obtain ⟨t, ht, rfl⟩ := R.proportional i φ hφ ψ hψ
    dsimp only [m]
    split
    · exact mul_neg_of_pos_of_neg ht (by assumption : φ (latticePoint b) < 0)
    · rw [latticePoint_neg, map_neg]
      exact neg_lt_zero.mpr (mul_pos ht (lt_of_le_of_ne (le_of_not_gt (by assumption)) hn.symm))
  obtain ⟨c, hc, hv⟩ := negative_ray_bound (R.W i) (R.bound.finite i) (latticePoint m) hs
  obtain ⟨B, d, _, hall⟩ := R.bound.along (v := latticePoint m)
    (m := fun n ↦ n • m) (r := 0) le_rfl (by
      intro n
      rw [latticePoint_nsmul, sub_self, norm_zero])
  have hid : (if φ (latticePoint b) < 0 then (R.test b hg).T else
      (R.test b hg).T.symm) = R.A (ofAdd m) := by
    dsimp only [m, test]
    split
    · rfl
    · rw [ofAdd_neg, map_inv]
      rfl
  refine ⟨B, Real.exp c, d, (Real.exp_pos _).le, Real.exp_lt_one_iff.mpr hc, fun n _ ↦ ?_⟩
  have h := hall i c hv n
  rw [ofAdd_nsmul, map_pow] at h
  rw [hid]
  exact h

end LatticeData

end SmoothDynamics.RankOne.Coarse
