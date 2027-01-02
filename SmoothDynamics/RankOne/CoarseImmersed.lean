/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseLift
public import SmoothDynamics.RankOne.CoarseJoint
public import SmoothDynamics.RankOne.CoarseRate
import Mathlib.Tactic.Positivity

/-!
# Smooth chart changes from smooth actions and immersed full leaves

An action covering a continuous change of coordinates gives a smooth
change at every point by immersion. Against smooth tests, the full
plaques give uniform lifting near the centers. Joint continuity of
all derivatives then follows from the dense plaque theorem.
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

omit [FiniteDimensional ℝ W] in
theorem joint_of_uniform {c : M → J → J} (h : UniformlySmooth c)
    (hc : Continuous (uncurry c)) : ContinuousPlaqueDerivatives c := by
  let := FiniteDimensional.proper ℝ J
  let := FiniteDimensional.completeSpace ℝ J
  obtain ⟨r, hr, hs, hb⟩ := h.bounds
  choose A _ hA using hb
  have hd : DensePlaques c univ (ball 0 r) A :=
    DensePlaques.of_continuousAt dense_univ isOpen_ball (fun _ _ _ ↦ hc.continuousAt)
      (fun x _ ↦ hs x) (fun j _ x _ z hz ↦ hA j x z hz)
  intro x
  have ht : ∀ᶠ a : M × J in 𝓝 (x, 0), a.2 ∈ ball 0 r :=
    continuousAt_snd.preimage_mem_nhds (ball_mem_nhds _ hr)
  filter_upwards [ht] with a ha
  exact ⟨hs a.1 a.2 ha, fun k ↦ hd.continuousAt_iteratedFDeriv k a.1 ha⟩

/-- One original plaque family in global immersed coordinates. -/
structure Immersed (I : ModelWithCorners ℝ E H) (e : M → W) (p : M → J → M) : Prop where
  observe : ContMDiff I 𝓘(ℝ, W) ∞ e
  regular : RegularPlaques I p W
  joint : ∀ x, ∀ z ∈ ball 0 1, ContinuousAt (uncurry p) (x, z)
  smooth : ∀ x, ContMDiff 𝓘(ℝ, J) I ∞ (p x)
  inject : ∀ x z, Injective (fderiv ℝ (e ∘ p x) z)

namespace Immersed

variable (P : Immersed I e p)

omit [FiniteDimensional ℝ J] [FiniteDimensional ℝ W] in
theorem test [CompactSpace M] (hp : RegularPlaques I p W) {φ : M → W}
    (hφ : ContMDiff I 𝓘(ℝ, W) ∞ φ) :
    UniformlySmooth (fun x ↦ φ ∘ p x) := by
  refine ⟨1, one_pos, fun x z hz ↦ ?_, ?_⟩
  · exact (contMDiffAt_iff_contDiffAt.mp ((hφ _).comp z
      (hp.smooth x z hz))).contDiffWithinAt
  rintro (_ | j)
  · obtain ⟨C, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine ⟨|C| + 1, by positivity, fun x z _ ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact (hc _ (mem_univ _)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  · obtain ⟨C, hc⟩ := hp.tests φ hφ (j + 1) (Nat.succ_pos j)
    exact ⟨|C| + 1, by positivity, fun x z hz ↦ (hc x z hz).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

include P in
theorem lift {g : M → M} {c : M → J → J}
    (hg : ContMDiff I I ∞ g) (hc : ∀ x, Continuous (c x))
    (he : ∀ x z, g (p x z) = p (g x) (c x z)) (x : M) :
    ContDiff ℝ ∞ (c x) := by
  have hh : (e ∘ p (g x)) ∘ c x = e ∘ g ∘ p x := by
    funext z
    simp only [comp_apply, he]
  have ha : ContDiff ℝ ∞ ((e ∘ p (g x)) ∘ c x) := by
    rw [hh]
    exact contMDiff_iff_contDiff.mp (P.observe.comp (hg.comp (P.smooth x)))
  have hb := contMDiff_iff_contDiff.mp (P.observe.comp (P.smooth (g x)))
  exact contDiff_iff_contDiffAt.mpr fun z ↦ lift_smooth_at ha.contDiffAt hb.contDiffAt
    (hc x).continuousAt (P.inject _ _)

include P in
theorem lift_derivatives [CompactSpace M] {g : M → M} {c : M → J → J}
    (hg : ContMDiff I I ∞ g) (hc : Continuous (uncurry c)) (hz : ∀ x, c x 0 = 0)
    (he : ∀ x z, g (p x z) = p (g x) (c x z)) :
    ContinuousPlaqueDerivatives c := by
  let := FiniteDimensional.completeSpace ℝ W
  have ha := test P.regular (P.observe.comp hg)
  have hb := (test P.regular P.observe).reindex g
  have hd := (observed_continuous P.regular P.observe P.joint).comp hg.continuous
  apply joint_of_uniform _ hc
  exact lift_uniform ha hb hd (fun x ↦ P.inject (g x) 0)
    (UniformSmall.of_compact (fun _ ↦ hc.continuousAt) hz) hz
    (fun x z ↦ congrArg e (he x z).symm)

end Immersed

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : Marking M Z J} {g : M → M} {T : Z ≃L[ℝ] Z}

omit [FiniteDimensional ℝ J] [NormedSpace ℝ J] in
theorem Acts.chart (h : Acts K p g T) (x : M) (w : J) :
    g (p x w) = p (g x) (K.change g T x w) := by
  obtain ⟨z, rfl⟩ := (K.chart x).surjective w
  rw [K.change_apply, h]

theorem Acts.smooth (h : Acts K p g T) (P : Immersed I e p) (hg : ContMDiff I I ∞ g) :
    ∀ x, ContDiff ℝ ∞ (K.change g T x) :=
  P.lift (c := fun x ↦ K.change g T x) hg (fun x ↦ (K.change g T x).continuous) h.chart

theorem Acts.derivatives [CompactSpace M] (h : Acts K p g T) (P : Immersed I e p)
    (hg : ContMDiff I I ∞ g) : ContinuousPlaqueDerivatives (fun x ↦ K.change g T x) :=
  P.lift_derivatives hg (K.joint_change hg.continuous T) (K.change_zero _ _) h.chart

section Diffeomorphism

variable {f : M ≃ₘ⟮I, I⟯ M}

theorem Acts.smooth_inverse (h : Acts K p f T) (P : Immersed I e p) :
    ∀ x, ContDiff ℝ ∞ (K.change f T x).symm := by
  intro x
  have h' : Acts K p f.symm T.symm := Acts.inverse (g := f.toEquiv) h
  have hh : (K.change f T x).symm = K.change f.symm T.symm (f x) := by
    ext z
    change K.chart x (T.symm ((K.chart (f x)).symm z)) =
      K.chart (f.symm (f x)) (T.symm ((K.chart (f x)).symm z))
    rw [f.symm_apply_apply]
  rw [hh]
  exact h'.smooth P f.symm.contMDiff _

end Diffeomorphism


end SmoothDynamics.RankOne.Coarse
