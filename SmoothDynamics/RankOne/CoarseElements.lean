/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseImmersed
public import SmoothDynamics.RankOne.CoarseWallSequence

/-!
# The original, test and wall elements on a full summand

Use the full immersion to obtain smoothness of the coordinate changes
for each of these actions. In particular no differentiability of the
marked conjugacy enters the argument.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

universe u

variable {M E H : Type*} {J W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    [FiniteDimensional ℝ J] [FiniteDimensional ℝ W] {p : M → J → M} {e : M → W}
    {N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Original contracting element on one full summand. The map in the
marked smooth chart is required to contract at the origin, with no
uniform constant supplied. -/
structure Generator (I : ModelWithCorners ℝ E H) (e : M → W) (p : M → J → M)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (N : ℕ) where
  marking : Marking M Z J
  flag : LinearFlag Z N
  F : M ≃ₘ⟮I, I⟯ M
  A : Z ≃L[ℝ] Z
  stable : gelfandRadius A.toContinuousLinearMap < 1
  preserves : flag.Preserved A
  action : Acts marking p F A
  contracts : ∀ x, ‖fderiv ℝ (marking.change F A x) 0‖ < 1
  B : W → W
  extension : ∀ x, B (e (F x)) = e x
  outer : ∀ x, ContDiffAt ℝ ∞ B (e x)
  d : Set M
  dense : Dense d
  maps : MapsTo F d d
  cycles : ∀ x ∈ d, ∃ m : ℕ, 0 < m ∧ F^[m] x = x

namespace Generator

variable (D : Generator I e p Z N)

/-- The candidate action and its linear expression in the same marking. -/
structure Element (g : M ≃ₘ⟮I, I⟯ M) where
  T : Z ≃L[ℝ] Z
  commutes : Function.Commute D.F g
  action : Acts D.marking p g T
  preserves : D.flag.Preserved T

/-- Wall elements in the stabilizer and estimates on their original
linear operators. The maps k need only act in the indicated full
plaque at the specified center. -/
structure WallElements (i : Fin N) (x : M) where
  U : ℕ → Z ≃L[ℝ] Z
  preserves : ∀ n, D.flag.Preserved (U n)
  commutes : ∀ n, Function.Commute (U n) D.A
  k : ℕ → M ≃ₘ⟮I, I⟯ M
  expression : ∀ n z, k n (p x (D.marking.chart x z)) =
    p x (D.marking.chart x (U n z))
  bounds : WallBounds D.flag i U

variable [CompactSpace M]

/-- Smoothness in the original charts and the joint derivative
bounds come from the immersion and compactness. -/
noncomputable def data (P : Immersed I e p) : Marked e p Z N where
  H := D.marking
  L := D.flag
  F := D.F.toHomeomorph
  A := D.A
  stable := D.stable
  preserves := D.preserves
  action := D.action
  smooth := D.action.smooth P D.F.contMDiff
  inverse := D.action.smooth_inverse P
  derivatives := D.action.derivatives P D.F.contMDiff
  contracts := D.contracts
  B := D.B
  extension := D.extension
  outer := D.outer
  d := D.d
  dense := D.dense
  maps := D.maps
  cycles := D.cycles

variable {D} {g : M ≃ₘ⟮I, I⟯ M}

def Element.test (G : D.Element g) (P : Immersed I e p) :
    TestAction (D.data P) g.toEquiv where
  T := G.T
  commutes := G.commutes
  action := G.action
  preserves := G.preserves
  diff x := (G.action.smooth P g.contMDiff x).differentiable (by simp) 0

omit [CompactSpace M] in
theorem smooth_on_leaf (P : Immersed I e p) (x : M) (a : J ≃ₜ J)
    (f : M ≃ₘ⟮I, I⟯ M) (h : ∀ z, f (p x z) = p x (a z)) :
    ContDiff ℝ ∞ a := by
  have he : (e ∘ p x) ∘ a = e ∘ f ∘ p x := by
    funext z
    simp only [comp_apply, h]
  have h₁ : ContDiff ℝ ∞ ((e ∘ p x) ∘ a) := by
    rw [he]
    exact contMDiff_iff_contDiff.mp (P.observe.comp (f.contMDiff.comp (P.smooth x)))
  have h₂ := contMDiff_iff_contDiff.mp (P.observe.comp (P.smooth x))
  exact contDiff_iff_contDiffAt.mpr fun z ↦ lift_smooth_at h₁.contDiffAt h₂.contDiffAt
    a.continuous.continuousAt (P.inject _ _)

def WallElements.sequence {x : M} {i : Fin N} (S : D.WallElements i x)
    (P : Immersed I e p) : WallSequence (D.data P) i x := by
  let a := fun n ↦ D.marking.change id (S.U n) x
  have h (n) (z) : S.k n (p x z) = p x (a n z) := by
    obtain ⟨u, rfl⟩ := (D.marking.chart x).surjective z
    unfold a
    rw [S.expression, D.marking.change_apply]
    rfl
  refine ⟨S.U, S.preserves, S.commutes, fun n ↦ smooth_on_leaf P x (a n) (S.k n) (h n),
    fun n ↦ smooth_on_leaf P x (a n).symm (S.k n).symm ?_, S.bounds⟩
  intro z
  apply (S.k n).injective
  change S.k n ((S.k n).symm (p x z)) = S.k n (p x ((a n).symm z))
  rw [(S.k n).apply_symm_apply, h, Homeomorph.apply_symm_apply]

end Generator


end SmoothDynamics.RankOne.Coarse
