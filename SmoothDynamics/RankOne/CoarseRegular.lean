/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseScale
public import SmoothDynamics.RankOne.PlaqueCriterion

/-!
# Restriction of full plaques to smooth slope charts

Composition gives all positive derivative bounds against a smooth
ambient test. The tangent column is computed by differentiating in
the same immersion as the full plaques.
-/

@[expose] public section

open Filter Function Metric Set Topology
open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {R : ℕ → M → E → E}
    {i N : ℕ} {v : M → E → E} {p : M → E → M}

/-- In full plaque coordinates g preserves the fixed sets of the
endpoint selectors. Differentiability is asked only on the full
plaques, at their centers. -/
def Carries (R : ℕ → M → E → E) (N : ℕ) (p : M → E → M) (g : M → M) : Prop :=
  ∀ x, ∃ r : E → E, r 0 = 0 ∧ DifferentiableAt ℝ r 0 ∧
    ∀ᶠ z in 𝓝 (0 : E), g (p x z) = p (g x) (r z) ∧
      ∀ i, i < N → R i x z = z → R i (g x) (r z) = r z

theorem Slice.preserves (S : Slice R i v J) {g : M → M} (hi : i < N)
    (h : Carries R N p g) {a : ℝ} (ha : 0 < a) :
    PreservesPlaques g (S.plaque p a) := by
  intro x
  obtain ⟨r, hr, hd, he⟩ := h x
  let f := fun z : J ↦ S.param x (a • z)
  have hf : f 0 = 0 := by simp [f, S.regular.zero]
  have hdf : DifferentiableAt ℝ f 0 := by
    have hp : ContDiffAt ℝ ∞ (S.param x) (a • (0 : J)) := by
      rw [smul_zero]
      exact S.regular.smooth x
    exact (hp.comp 0 (contDiffAt_const.smul contDiffAt_id)).differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ r (f 0) := by rw [hf]; exact hd
  let l := a⁻¹ • S.frame.row (g x)
  refine ⟨l ∘ r ∘ f, by simp [hf, hr], l.differentiableAt.comp _ (hdr.comp _ hdf), ?_⟩
  have ht : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hf] using hdf.continuousAt.tendsto
  have ht' : Tendsto r (𝓝 0) (𝓝 0) := by simpa only [hr] using hd.continuousAt.tendsto
  have hh : Tendsto (fun z : J ↦ a • z) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun z : J ↦ a • z := continuous_const.smul continuous_id
    simpa only [smul_zero] using hc.tendsto 0
  filter_upwards [ht.eventually he, hh.eventually S.image, (ht'.comp ht).eventually S.inverse]
    with z hz h₁ h₂
  have hm : S.param (g x) (S.frame.row (g x) (r (f z))) = r (f z) :=
    h₂ (g x) (hz.2 i hi (h₁ x))
  change g (p x (f z)) = p (g x) (S.param (g x) (a • a⁻¹ • S.frame.row (g x) (r (f z))))
  rw [smul_inv_smul₀ ha.ne', hm, hz.1]

variable {F H W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W}

theorem UnitDisk.restrict_plaques {f : M → J → E} (hf : UnitDisk f)
    (hp : RegularPlaques I p W) (hm : ∀ z ∈ ball 0 1, ∀ x, f x z ∈ ball 0 1) :
    RegularPlaques I (fun x ↦ p x ∘ f x) W := by
  refine ⟨fun x ↦ by simp [hf.zero, hp.center], fun x z hz ↦ ?_, ?_⟩
  · exact (hp.smooth x _ (hm z hz x)).comp z
      (contMDiffAt_iff_contDiffAt.mpr (hf.smooth x z hz))
  intro φ hφ j hj
  choose! A hA using hp.tests φ hφ
  choose B hB using hf.bounds
  refine ⟨compositionEstimate A B j, fun x z hz ↦ ?_⟩
  have htest : ContDiffAt ℝ ∞ (φ ∘ p x) (f x z) :=
    contMDiffAt_iff_contDiffAt.mp ((hφ _).comp _ (hp.smooth x _ (hm z hz x)))
  exact composition_estimate (g := φ ∘ p x) (f := f x) hj (hf.smooth x z hz) htest
    (fun k hk _ ↦ hA k hk x _ (hm z hz x)) (fun k _ _ ↦ hB k x z hz)

theorem Slice.regular_plaques (S : Slice R i v J) (hp : RegularPlaques I p W) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, RegularPlaques I (S.plaque p a) W := by
  have hu : ∀ᶠ z in 𝓝 (0 : E), z ∈ ball 0 1 := ball_mem_nhds _ one_pos
  filter_upwards [S.regular.disks, scaled_eventually (S.regular.small hu)] with a ha hm
  exact ha.restrict_plaques hp hm

theorem Slice.column (S : Slice R i v J) (hp : RegularPlaques I p W) {a : ℝ}
    (hq : RegularPlaques I (S.plaque p a) W) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)) (x : M) (z : J) :
    centerTangent I (S.plaque p a x) (hq.center x) z =
      centerTangent I (p x) (hp.center x) (a • S.frame.column x z) := by
  let f := fun w : J ↦ S.param x (a • w)
  have hf : f 0 = 0 := by simp [f, S.regular.zero]
  have hs : ContDiffAt ℝ ∞ (S.param x) (a • (0 : J)) := by
    rw [smul_zero]
    exact S.regular.smooth x
  have hd : DifferentiableAt ℝ f 0 :=
    (hs.comp 0 (contDiffAt_const.smul contDiffAt_id)).differentiableAt (by simp)
  have ht : ContDiffAt ℝ ∞ (e ∘ p x) (f 0) := by
    rw [hf]
    exact contMDiffAt_iff_contDiffAt.mp
      ((he _).comp _ (hp.smooth _ _ (mem_ball_self one_pos)))
  apply hi x
  rw [centerTangent_test (hq.center x) (hq.smooth _ _ (mem_ball_self one_pos)) he,
    centerTangent_test (hp.center x) (hp.smooth _ _ (mem_ball_self one_pos)) he]
  change fderiv ℝ ((e ∘ p x) ∘ f) 0 z = _
  rw [fderiv_comp 0 (ht.differentiableAt (by simp)) hd, hf, ContinuousLinearMap.comp_apply]
  dsimp only [f]
  rw [fderiv_comp_smul, smul_zero, S.tangent]
  rfl


end SmoothDynamics.RankOne.Coarse
