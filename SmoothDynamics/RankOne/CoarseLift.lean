/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseCompact
public import SmoothDynamics.RankOne.JetEmbedding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Lifting smooth families through immersions

For each nearby family of immersions one ambient linear projection is
enough to produce square maps with a lower bound at the centers.
Compactness gives a finite bound independent of the selected projection.
Uniform inversion of the square maps then recovers the lifted maps.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

universe u

variable {X : Type*} {E W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A continuous lift through a smooth immersion is smooth. -/
theorem lift_smooth_at [FiniteDimensional ℝ E] {g : E → W} {c : E → E} {z : E}
    (h : ContDiffAt ℝ ∞ (g ∘ c) z) (hg : ContDiffAt ℝ ∞ g (c z)) (hc : ContinuousAt c z)
    (hi : Injective (fderiv ℝ g (c z))) : ContDiffAt ℝ ∞ c z := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨L, hL⟩ := (fderiv ℝ g (c z)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  have hl : LeftInverse L.toContinuousLinearMap (fderiv ℝ g (c z)) :=
    fun v ↦ DFunLike.congr_fun hL v
  obtain ⟨K, hk, _, he⟩ := exists_local_leftInverse (by simp : (∞ : ℕ∞ω) ≠ 0)
    hg (hg.differentiableAt (by simp)).hasFDerivAt hl
  exact (hk.comp z h).congr_of_eventuallyEq
    ((hc.eventually he).mono fun _ h' ↦ h'.symm)

variable [TopologicalSpace X] [CompactSpace X]

/-- Bounded ambient projections with a fixed lower bound after
composition with each embedding. Their choice need not be continuous. -/
theorem bounded_projections {L : X → E →L[ℝ] W}
    (hc : Continuous L) (hi : ∀ x, Injective (L x)) :
    ∃ (R : X → W →L[ℝ] E) (C : ℝ), 0 < C ∧ (∀ x, ‖R x‖ ≤ C) ∧
      ∀ x z, ‖z‖ ≤ 2 * ‖R x (L x z)‖ := by
  let U (C : ℝ) := {x | ∃ R : W →L[ℝ] E,
    ‖R‖ ≤ C ∧ ‖ContinuousLinearMap.id ℝ E - R.comp (L x)‖ < 1 / 2}
  have hu (C) : IsOpen (U C) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨R, hr, h⟩
    have hd : Continuous (fun y ↦ ‖ContinuousLinearMap.id ℝ E - R.comp (L y)‖) :=
      (continuous_const.sub (continuous_const.clm_comp hc)).norm
    filter_upwards [hd.continuousAt.eventually_lt continuousAt_const h] with y hy
    exact ⟨R, hr, hy⟩
  have hm : Monotone U := by
    rintro C D h x ⟨R, hr, hp⟩
    exact ⟨R, hr.trans h, hp⟩
  have hcover : univ ⊆ ⋃ C, U C := by
    intro x _
    obtain ⟨R, hR⟩ := (L x).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hi x))
    have he : R.toContinuousLinearMap.comp (L x) = ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.ext fun z ↦ DFunLike.congr_fun hR z
    refine mem_iUnion.mpr ⟨_, R.toContinuousLinearMap, le_rfl, ?_⟩
    rw [he, sub_self, norm_zero]
    exact one_half_pos
  obtain ⟨C, hC⟩ := isCompact_univ.elim_directed_cover U hu hcover hm.directed_le
  have h (x) := hC (mem_univ x)
  unfold U at h
  simp only [mem_ofPred_eq] at h
  choose R hr hp using h
  refine ⟨R, |C| + 1, by positivity, fun x ↦
    (hr x).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)), fun x z ↦ ?_⟩
  have hb := ((ContinuousLinearMap.id ℝ E - (R x).comp (L x)).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (hp x).le (norm_nonneg _))
  change ‖z - R x (L x z)‖ ≤ 1 / 2 * ‖z‖ at hb
  linarith only [hb, norm_le_norm_sub_add z (R x (L x z))]

/-- Uniform version of smooth lifting, requiring continuity of the
differentials of the target immersion only at the centers. -/
theorem lift_uniform [FiniteDimensional ℝ E] {f g : X → E → W} {c : X → E → E}
    (hf : UniformlySmooth f) (hg : UniformlySmooth g)
    (hc : Continuous (fun x ↦ fderiv ℝ (g x) 0))
    (hi : ∀ x, Injective (fderiv ℝ (g x) 0))
    (hsmall : UniformSmall c) (hzero : ∀ x, c x 0 = 0)
    (he : ∀ x z, g x (c x z) = f x z) : UniformlySmooth c := by
  obtain ⟨R, C, hC, hr, hL⟩ := bounded_projections hc hi
  let d := fun x z ↦ g x z - g x 0
  let b := fun x z ↦ f x z - g x 0
  have h₀ : UniformlySmooth (fun x (_ : E) ↦ g x 0) :=
    hg.comp (UniformlySmooth.linear (0 : E →L[ℝ] E)) (fun _ ↦ rfl)
  have hd : UniformlySmooth d := hg.sub h₀
  have hb : UniformlySmooth b := hf.sub h₀
  have hd₀ (x) : d x 0 = 0 := sub_self _
  have hb₀ (x) : b x 0 = 0 := by simp only [b, ← he, hzero, sub_self]
  have hR := UniformlySmooth.linear_family R hC hr
  have hder (x) : fderiv ℝ (R x ∘ d x) 0 = (R x).comp (fderiv ℝ (g x) 0) := by
    have ha := ((hg.at_zero x).differentiableAt (by simp)).hasFDerivAt.sub_const (g x 0)
    exact ((R x).hasFDerivAt.comp 0 ha).fderiv
  have hlow (x z) : ‖z‖ ≤ 2 * ‖fderiv ℝ (R x ∘ d x) 0 z‖ := by
    rw [hder]
    exact hL x z
  obtain ⟨u, hu⟩ := (hR.comp hd hd₀).local_inverse (fun x ↦ by simp [hd₀]) zero_lt_two hlow
  have hs := hu.smooth.comp (hR.comp hb hb₀) (fun x ↦ by simp [hb₀])
  obtain ⟨r, hr', hl⟩ := hu.left
  refine hs.congr ((hsmall r hr').mono ?_)
  intro x z hz
  have hh : b x z = d x (c x z) := by simp only [b, d, he]
  rw [comp_apply, comp_apply, hh]
  exact hl x _ hz


end SmoothDynamics.RankOne.Coarse
