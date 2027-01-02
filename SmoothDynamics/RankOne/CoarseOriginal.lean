/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseFull
public import SmoothDynamics.RankOne.CoarseImmersed
import Mathlib.Tactic.Positivity

/-!
# The original full leaf atlas

Start with global immersed full coordinates and a pointwise direct
sum. Smooth tests have continuous plaque derivatives. This yields
uniform test bounds, continuous tangent columns, uniform transversality
and Hölder bounds in bounded model coordinates.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

universe u

variable {M E H : Type*} {W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [IsManifold I ∞ M] {e : M → W}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] {ι : Type*} [Fintype ι] {J : ι → Type u}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, FiniteDimensional ℝ (J i)] {p : ∀ i, M → J i → M}

/-- Geometric input in the original full coordinates, before any
endpoint has been removed. The index i typically distinguishes the
stable and unstable foliations. -/
structure Original (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (e : M → W) (p : ∀ i, M → J i → M) : Prop where
  observe : ContMDiff I 𝓘(ℝ, W) ∞ e
  immersion : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)
  center : ∀ i x, p i x 0 = x
  smooth : ∀ i x, ContMDiff 𝓘(ℝ, J i) I ∞ (p i x)
  joint : ∀ i, Continuous (uncurry (p i))
  derivatives : ∀ i, ∀ φ : M → W, ContMDiff I 𝓘(ℝ, W) ∞ φ → ∀ k : ℕ,
    Continuous (fun q : M × J i ↦ iteratedFDeriv ℝ k (φ ∘ p i q.1) q.2)
  inject : ∀ i x z, Injective (fderiv ℝ (e ∘ p i x) z)
  direct : ∀ x, Bijective (assembleFrame J (fun i ↦ centerTangent I (p i x) (center i x)))

namespace Original

variable (O : Original I e p)

include O

theorem regular (i : ι) : RegularPlaques I (p i) W := by
  let := FiniteDimensional.proper ℝ (J i)
  refine ⟨O.center i, fun x z _ ↦ O.smooth i x z, fun φ hφ k _ ↦ ?_⟩
  obtain ⟨C, hc⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : J i) 1))
    |>.exists_bound_of_continuousOn (O.derivatives i φ hφ k).continuousOn
  exact ⟨C, fun x z hz ↦ hc (x, z) ⟨mem_univ _, ball_subset_closedBall hz⟩⟩

theorem initial : Initial I e p :=
  ⟨O.observe, O.immersion, O.regular, fun i _ _ _ ↦ (O.joint i).continuousAt, O.direct⟩

theorem full [I.Boundaryless] [FiniteDimensional ℝ E] [CompleteSpace W]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] : FullPlaques I e p :=
  O.initial.full

theorem immersed (i : ι) : Immersed I e (p i) :=
  ⟨O.observe, O.regular i, fun _ _ _ ↦ (O.joint i).continuousAt, O.smooth i, O.inject i⟩

/-- Smooth observation is uniformly Lipschitz on each bounded disk of
the original plaque coordinates. -/
theorem lipschitz (i : ι) : BoundedHolder (fun x ↦ e ∘ p i x) 1 := by
  let := FiniteDimensional.proper ℝ (J i)
  intro r _
  obtain ⟨C, hc⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : J i) r))
    |>.exists_bound_of_continuousOn (O.derivatives i e O.observe 1).continuousOn
  refine ⟨|C| + 1, by positivity, fun x u hu w hw ↦ ?_⟩
  have h : ContDiff ℝ ∞ (e ∘ p i x) :=
    contMDiff_iff_contDiff.mp (O.observe.comp (O.smooth i x))
  rw [Real.rpow_one]
  apply (convex_closedBall (0 : J i) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ h.differentiable (by simp) z) _
    (by rwa [mem_closedBall, dist_zero_right]) (by rwa [mem_closedBall, dist_zero_right])
  intro z hz
  rw [← norm_iteratedFDeriv_one]
  exact (hc (x, z) ⟨mem_univ _, hz⟩).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem observed {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}
    (i : ι) (D : Marked e (p i) Z n) : D.Observed := by
  have h := (O.lipschitz i).comp D.H.holder D.H.zero D.H.pos.le zero_le_one
  rw [mul_one] at h
  exact h

end Original


end SmoothDynamics.RankOne.Coarse
