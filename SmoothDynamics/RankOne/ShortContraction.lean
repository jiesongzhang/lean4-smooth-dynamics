/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ModelPlaque
public import SmoothDynamics.RankOne.ImmersionBounds
import Mathlib.Tactic.Positivity

/-!
# The short contraction and the long iterate

The contraction is fixed before the iterate on the given ray is chosen.
Commutation produces the equation needed for absorption. Derivatives
of the outer map are bounded on the compact observed manifold. The
estimates on the chart maps for one fixed smooth test can depend
arbitrarily on that test.
-/

@[expose] public section

open Function Filter Set Metric Topology
open scoped Manifold ContDiff

namespace SmoothDynamics.RankOne

variable {X J V W : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A fixed contraction in centered plaque coordinates, together with
a smooth extension of the inverse on the observed manifold. -/
structure ShortContraction (e : X → W) (p : X → J → X) (F : Equiv.Perm X) where
  /-- Coordinate form of the fixed contracting step. -/
  c : X → J → J
  /-- Extension of the inverse step to the ambient space. -/
  B : W → W
  /-- Common upper bound for the source derivative. -/
  q : ℝ
  pos : 0 < q
  small : q < 1
  fixes : ∀ x, c x 0 = 0
  smooth : ∀ x, ∀ u ∈ ball 0 1, ContDiffAt ℝ ∞ (c x) u
  first : ∀ x, ∀ u ∈ ball 0 1, ‖fderiv ℝ (c x) u‖ ≤ q
  bounds : ∀ j : ℕ, ∃ D : ℝ, ∀ x, ∀ u ∈ ball 0 1,
    ‖iteratedFDeriv ℝ j (c x) u‖ ≤ D
  step : ∀ x, ∀ u ∈ ball 0 1, F (p x u) = p (F x) (c x u)
  extension : ∀ x, B (e (F x)) = e x
  outer : ∀ x, ContDiffAt ℝ ∞ B (e x)

variable {g : X → X} {e : X → W} {p : X → J → X} {F : Equiv.Perm X}
    {T : V →L[ℝ] V}

namespace ShortContraction

variable (S : ShortContraction e p F)

/-- Shifting the center along the fixed contraction leaves the long
iterate unchanged. -/
def shift (F : Equiv.Perm X) (i : ℕ × X) : ℕ × X := (i.1, F i.2)

theorem equation (hc : Function.Commute F g) (i : ℕ × X) :
    EqOn (observedPlaques g e p i)
      (S.B ∘ observedPlaques g e p (shift F i) ∘ S.c i.2) (ball 0 1) := by
  rintro u hu
  change e (g^[i.1] (p i.2 u)) = S.B (e (g^[i.1] (p (F i.2) (S.c i.2 u))))
  rw [← S.step _ _ hu, ← hc.iterate_right i.1 _, S.extension]

variable [TopologicalSpace X] [CompactSpace X]

theorem outer_bound (he : Continuous e) (j : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j S.B (e x)‖ ≤ C := by
  have h : ContinuousOn (iteratedFDeriv ℝ j S.B) (range e) := by
    rintro _ ⟨x, rfl⟩
    exact ((S.outer x).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C, hb⟩ := (isCompact_range he).exists_bound_of_continuousOn h
  exact ⟨C, fun x ↦ hb _ (mem_range_self _)⟩

/-- Assemble the full contraction equation, including its uniform
Hölder and higher derivative estimates. -/
theorem family (hc : Function.Commute F g) (he : Continuous e)
    (hs : ∀ i, ∀ u ∈ ball (0 : J) 1, ContDiffAt ℝ ∞ (observedPlaques g e p i) u)
    (A : ModelPlaque g e p T) (hT : gelfandRadius T < 1) :
    ∃ M H L, ContractingFamily (shift F) (observedPlaques g e p)
      (fun _ ↦ S.B) (fun i ↦ S.c i.2) M S.q (A.θ * A.θ) H L := by
  choose D hD using S.bounds
  choose K hK using S.outer_bound he
  let b := fun j ↦ max (max (D j) (K j)) 0
  let L := fun r ↦ ∑ j ∈ Finset.range (r + 1), b j
  have hl {j r : ℕ} (hjr : j ≤ r) : b j ≤ L r :=
    Finset.single_le_sum (f := b) (fun k _ ↦ le_max_right _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjr))
  obtain ⟨H, hh, ha⟩ := A.uniform_holder hT
  refine ⟨K 1, H, L, S.pos, S.small, mul_pos A.pos A.pos,
    (mul_le_of_le_one_right A.pos.le A.lt_one.le).trans_lt A.lt_one,
    hh, hs, fun i ↦ S.smooth i.2, fun i u _ ↦ S.outer _, fun i ↦ S.fixes i.2,
    fun i ↦ S.first i.2, ?_, ?_, ?_, fun i u hu w hw ↦ ha i w hw u hu, S.equation hc⟩
  · intro i u _
    rw [← norm_iteratedFDeriv_one]
    exact hK 1 _
  · intro i u hu r j _ hjr
    exact (hD j i.2 u hu).trans ((le_max_left (D j) (K j)).trans
      ((le_max_left _ _).trans (hl hjr)))
  · intro i u _ r j _ hjr
    exact (hK j _).trans ((le_max_right (D j) (K j)).trans
      ((le_max_left _ _).trans (hl hjr)))

end ShortContraction

end SmoothDynamics.RankOne
