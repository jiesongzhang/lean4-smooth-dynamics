/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NullLines
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.CompactOpen
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The displacement of a compact observable

The family indexed by the Lie algebra acts by permutations. The hypotheses
on group identities are only imposed after evaluation by the observable.
This allows one to lift a linear section from a quotient Lie algebra even
if the quotient group does not act on the original space.
-/

@[expose] public section

namespace SmoothDynamics.RankOne

variable {X : Type*} [TopologicalSpace X]

/-- The supremum norm is unchanged by a bijective reindexing. -/
theorem norm_eq_of_reindex [CompactSpace X] (f g : C(X, ℝ)) (e : Equiv.Perm X)
    (h : ∀ x, f (e x) = g x) : ‖f‖ = ‖g‖ := by
  apply le_antisymm
  · refine (f.norm_le (norm_nonneg _)).mpr fun x ↦ ?_
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [h]
    exact g.norm_coe_le_norm y
  · refine (g.norm_le (norm_nonneg _)).mpr fun x ↦ ?_
    rw [← h]
    exact f.norm_coe_le_norm _

variable {L : Type*} [LieRing L] [TopologicalSpace L]

/-- Real-valued observations of the right translations by exponentials.
The given representatives may differ by translations fixing the observable. -/
structure TranslationData (A : L → Equiv.Perm X) (φ : X → ℝ) : Prop where
  zero : ∀ x, φ (A 0 x) = φ x
  continuous : Continuous (fun p : L × X ↦ φ (A p.1 p.2) - φ p.2)
  conjugate : ∀ z y, ⁅z, ⁅z, y⁆⁆ = 0 → ∀ x,
    φ (A (y + ⁅z, y⁆) x) = φ (A (-z) (A y (A z x)))

namespace TranslationData

variable {A : L → Equiv.Perm X} {φ : X → ℝ} (d : TranslationData A φ)

/-- Family of differences, jointly continuous before currying. -/
noncomputable def difference : C(L × X, ℝ) :=
  ⟨_, d.continuous⟩

variable [CompactSpace X]

/-- Uniform displacement in the space of continuous functions. -/
noncomputable def displacement (z : L) : ℝ :=
  ‖d.difference.curry z‖

theorem displacement_continuous : Continuous d.displacement :=
  d.difference.curry.continuous.norm

theorem displacement_zero_iff (z : L) :
    d.displacement z = 0 ↔ ∀ x, φ (A z x) = φ x := by
  rw [displacement, norm_eq_zero]
  constructor
  · intro h x
    have hx := congrArg (fun f : C(X, ℝ) ↦ f x) h
    exact sub_eq_zero.mp hx
  · intro h
    apply ContinuousMap.ext
    intro x
    exact sub_eq_zero.mpr (h x)

variable [LieAlgebra ℝ L]

theorem null_iff (z : L) : NullLine d.displacement z ↔
    ∀ t : ℝ, ∀ x, φ (A (t • z) x) = φ x := by
  have hzero : d.displacement 0 = 0 := (d.displacement_zero_iff 0).mpr d.zero
  simp only [NullLine, hzero, displacement_zero_iff]

theorem conjugation_invariance (z : L) (hz : NullLine d.displacement z) (y : L)
    (hy : ⁅z, ⁅z, y⁆⁆ = 0) :
    d.displacement (y + ⁅z, y⁆) = d.displacement y := by
  have hp : ∀ x, φ (A z x) = φ x := by simpa only [one_smul] using (d.null_iff z).mp hz 1
  have hm : ∀ x, φ (A (-z) x) = φ x := by
    simpa only [neg_one_smul] using (d.null_iff z).mp hz (-1)
  symm
  unfold displacement
  refine norm_eq_of_reindex _ _ (A z) ?_
  intro x
  change φ (A y (A z x)) - φ (A z x) = φ (A (y + ⁅z, y⁆) x) - φ x
  rw [d.conjugate z y hy, hm, hp]

theorem displacement_invariant (T : Module.End ℝ L) (g : Equiv.Perm X)
    (hg : ∀ x, φ (g x) = φ x)
    (ht : ∀ y x, φ (A (T y) (g x)) = φ (g (A y x))) (y : L) :
    d.displacement (T y) = d.displacement y := by
  unfold displacement
  refine norm_eq_of_reindex _ _ g ?_
  intro x
  change φ (A (T y) (g x)) - φ (g x) = φ (A y x) - φ x
  rw [ht, hg, hg]

include d in
/-- Once the central kernel is removed, unipotent symmetries of the
observable are trivial on the quotient Lie algebra. -/
theorem unipotent_trivial [LieModule.IsNilpotent L L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L]
    (hcenter : ∀ z, (∀ t : ℝ, ∀ x, φ (A (t • z) x) = φ x) → (∀ y : L, ⁅z, y⁆ = 0) → z = 0)
    (T : Module.End ℝ L) (hn : IsNilpotent (T - 1)) (g : Equiv.Perm X)
    (hg : ∀ x, φ (g x) = φ x)
    (ht : ∀ y x, φ (A (T y) (g x)) = φ (g (A y x))) :
    T = 1 :=
  unipotent_eq_one_of_no_central d.displacement_continuous
    (fun z hz ↦ hcenter z ((d.null_iff z).mp hz)) d.conjugation_invariance
    T hn (d.displacement_invariant T g hg ht)

end TranslationData

end SmoothDynamics.RankOne
