/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CompactPlaqueFamily
import SmoothDynamics.RankOne.Interpolation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuity of derivatives from uniform smoothness

A jointly continuous family with uniform bounds on all derivatives has
jointly continuous plaque derivatives on a smaller neighborhood. We apply
the first derivative interpolation estimate on compact balls at every
order. The ball used in the interpolation may shrink with the point and
the error tolerance, while the common domain of continuity stays fixed.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι F : Type*} {E : Type} [TopologicalSpace ι]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

private theorem close_on_compact {f : ι → E → F} {s : Set E} (hs : IsCompact s)
    (i : ι) (hc : ∀ x ∈ s, ContinuousAt (uncurry f) (i, x))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ j in 𝓝 i, ∀ z ∈ s, ‖f j z - f i z‖ < δ := by
  let U := {p : ι × E | ‖f p.1 p.2 - f i p.2‖ < δ}
  have hU : {i} ×ˢ s ⊆ interior U := by
    rintro ⟨j, z⟩ ⟨hj, hz⟩
    change j = i at hj
    subst j
    have h : ContinuousAt (fun p : ι × E ↦ f i p.2) (i, z) :=
      (hc z hz).comp (x := (i, z)) (g := uncurry f) (f := fun p : ι × E ↦ (i, p.2))
        (continuousAt_const.prodMk continuousAt_snd)
    exact mem_interior_iff_mem_nhds.mpr
      (((hc z hz).sub h).norm.eventually (gt_mem_nhds (by simpa using hδ)))
  obtain ⟨_, _, hu, _, hi, hV, ht⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior hU
  filter_upwards [hu.mem_nhds (hi (mem_singleton i))] with j hj
  exact fun z hz ↦ interior_subset (ht (show (j, z) ∈ _ from ⟨hj, hV hz⟩))

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F]

private theorem joint_fderiv {f : ι → E → F} {s : Set E} (hs : IsOpen s)
    (hd : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (f i) x)
    (hc : ∀ i, ∀ x ∈ s, ContinuousAt (uncurry f) (i, x))
    {K : ℝ} (hK : 0 < K) (hb : ∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ 2 (f i) x‖ ≤ K)
    (i : ι) (x : E) (hx : x ∈ s) :
    ContinuousAt (fun p : ι × E ↦ fderiv ℝ (f p.1) p.2) (i, x) := by
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let a := min (r / 2) (ε / (8 * K))
  have ha : 0 < a := lt_min (half_pos hr) (by positivity)
  have ha' : a ≤ r / 2 := min_le_left _ _
  have haK : a * (8 * K) ≤ ε := (le_div_iff₀ (by positivity : 0 < 8 * K)).mp
    (min_le_right _ _)
  let δ := ε * a / 16
  have hδ : 0 < δ := by unfold δ; positivity
  have hval := close_on_compact (isCompact_closedBall x r) i
    (f := f) (fun z hz ↦ hc i z (hr' hz)) hδ
  have hdy := ((hd i x hx).continuousAt_fderiv (by simp)).tendsto
  have hj : Tendsto Prod.fst (𝓝 (i, x)) (𝓝 i) := continuousAt_fst
  have hy : Tendsto Prod.snd (𝓝 (i, x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hj.eventually hval, hy (ball_mem_nhds _ (half_pos hr)),
    (hdy.comp hy) (ball_mem_nhds _ (half_pos hε))] with p hp hpx hpy
  have hsub : closedBall p.2 a ⊆ closedBall x r := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    change dist p.2 x < r / 2 at hpx
    linarith only [hz, hpx, ha', dist_triangle z p.2 x]
  have hi := hsub.trans hr'
  have h₀ : p.2 ∈ closedBall p.2 a := mem_closedBall_self ha.le
  have hdiff (z : E) (hz : z ∈ closedBall p.2 a) :
      ContDiffAt ℝ ∞ (f p.1 - f i) z :=
    (hd p.1 z (hi hz)).sub (hd i z (hi hz))
  have hbound : ‖fderiv ℝ (f p.1 - f i) p.2‖ ≤ (2 * δ + 2 * K * a * a) / a := by
    refine fderiv_bound_at_scale ha (by positivity) (by positivity)
      (fun z hz ↦ (hdiff z hz).differentiableAt (by simp))
      (fun z hz ↦ ((hdiff z hz).fderiv_right (m := 1) (by simp)).differentiableAt_one) ?_ ?_
    · intro z hz
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv,
        iteratedFDeriv_sub_apply (i := 2) ((hd p.1 z (hi hz)).of_le (by simp))
          ((hd i z (hi hz)).of_le (by simp)), two_mul]
      exact (norm_sub_le ..).trans (add_le_add (hb _ _ (hi hz)) (hb _ _ (hi hz)))
    · intro z hz
      have hz' : z ∈ closedBall p.2 a := by rw [mem_closedBall, dist_eq_norm, hz]
      rw [two_mul]
      exact (norm_sub_le ..).trans
        (add_le_add (hp z (hsub hz')).le (hp p.2 (hsub h₀)).le)
  refine lt_of_le_of_lt (dist_triangle _ (fderiv ℝ (f i) p.2) _) ?_
  refine add_lt_of_lt_sub_right ?_
  have hb' : dist (fderiv ℝ (f p.1) p.2) (fderiv ℝ (f i) p.2) < ε / 2 := by
    rw [dist_eq_norm, ← fderiv_sub ((hd p.1 _ (hi h₀)).differentiableAt (by simp))
      ((hd i _ (hi h₀)).differentiableAt (by simp))]
    refine hbound.trans_lt ((div_lt_iff₀ ha).mpr ?_)
    dsimp only [δ]
    linarith only [mul_le_mul_of_nonneg_right haK ha.le, mul_pos hε ha]
  have hlast : dist (fderiv ℝ (f i) p.2) (fderiv ℝ (f i) x) < ε / 2 := hpy
  change dist (fderiv ℝ (f p.1) p.2) _ < ε - dist _ (fderiv ℝ (f i) x)
  linarith only [hb', hlast]

private theorem joint_all {f : ι → E → F} {s : Set E} (hs : IsOpen s)
    (hd : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (f i) x)
    (hc : ∀ i, ∀ x ∈ s, ContinuousAt (uncurry f) (i, x))
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C)
    (i : ι) (x : E) (hx : x ∈ s) (k : ℕ) :
    ContinuousAt (fun p : ι × E ↦ iteratedFDeriv ℝ k (f p.1) p.2) (i, x) := by
  induction k generalizing F with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.comp (hc i x hx)
  | succ k ih =>
    obtain ⟨_, hK, h₂⟩ := hb 2
    have h := ih (f := fun i ↦ fderiv ℝ (f i))
      (fun i z hz ↦ (hd i z hz).fderiv_right (by simp)) (joint_fderiv hs hd hc hK h₂)
      (fun j ↦ by simpa only [norm_iteratedFDeriv_fderiv] using hb (j + 1))
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.continuous.continuousAt.comp h

/-- Uniform estimates upgrade joint continuity of values to joint continuity
of all plaque derivatives on a common neighborhood. -/
theorem UniformlySmooth.continuous_derivatives [CompactSpace ι] {f : ι → E → F}
    (hf : UniformlySmooth f)
    (hc : ∀ i, ∀ᶠ p in 𝓝 (i, 0), ContinuousAt (uncurry f) p) :
    ContinuousPlaqueDerivatives f := by
  obtain ⟨r, hr, hd, hb⟩ := hf.bounds
  obtain ⟨s, hs, h⟩ := UniformNear.of_compact
    (P := fun i x ↦ ContinuousAt (uncurry f) (i, x)) hc
  let U := ball (0 : E) (min r s)
  have hi : U ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hj : U ⊆ ball 0 s := ball_subset_ball (min_le_right _ _)
  have hd' (i) (x) (hx : x ∈ U) := hd i x (hi hx)
  have hb' (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C := by
    obtain ⟨C, hC, hk⟩ := hb k
    exact ⟨C, hC, fun i x hx ↦ hk i x (hi hx)⟩
  intro i
  have ht : Tendsto Prod.snd (𝓝 (i, (0 : E))) (𝓝 0) := continuousAt_snd
  filter_upwards [ht (ball_mem_nhds _ (lt_min hr hs))] with p hp
  exact ⟨hd' p.1 p.2 hp, joint_all isOpen_ball hd' (fun j z hz ↦ h j z (hj hz)) hb' p.1 p.2 hp⟩

end SmoothDynamics.RankOne
