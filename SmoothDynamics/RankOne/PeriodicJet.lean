/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetContraction
public import SmoothDynamics.RankOne.JetImmersion
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.Convex

/-!
# From a finite Taylor identity to a proper smooth jet embedding

The starting data are a contracting smooth return, an approximate coordinate
`u` with a split first derivative and a linear automorphism `T`. We require
the Taylor coefficients of `T ∘ u - u ∘ f` below order `d` to vanish, and
impose a growth gap between the inverse of `T` and the return. All estimates
of higher derivatives along the orbit are then consequences. In the notation
of Lemma 2.2, `d` in this file is one more than the degree of the jet.
-/

@[expose] public section

open Filter Function Metric Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

universe uE

variable {E V : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : E → E} {T : V ≃L[ℝ] V} {u : E → V}

/-- The first derivative of the Taylor identity gives the required linear
intertwining equation without any information about higher derivatives. -/
theorem linear_intertwining_of_jet {F : E →L[ℝ] E} {U : E →L[ℝ] V}
    (hfix : f 0 = 0) (hf : HasFDerivAt f F 0) (hu : HasFDerivAt u U 0)
    (hflat : iteratedFDeriv ℝ 1 (jetTaylorError f T u 0) 0 = 0) :
    Semiconj U F T := by
  have hu' : HasFDerivAt u U (f 0) := by rw [hfix]; exact hu
  have hd : HasFDerivAt (jetTaylorError f T u 0)
      (T.toContinuousLinearMap.comp U - U.comp F) 0 :=
    (T.toContinuousLinearMap.hasFDerivAt.comp 0 hu).sub (hu'.comp 0 hf)
  have hn : ‖T.toContinuousLinearMap.comp U - U.comp F‖ = 0 := by
    rw [← hd.fderiv, ← norm_iteratedFDeriv_one, hflat, norm_zero]
  have he := sub_eq_zero.mp (norm_eq_zero.mp hn)
  exact fun v => DFunLike.congr_fun he.symm v

/-- The strict bound at zero gives a uniform derivative estimate on a
closed ball. Both the closed ball and its interior are forward invariant. -/
theorem exists_contracting_chart (hf : ContDiff ℝ ∞ f)
    (hu : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ u x) (hfix : f 0 = 0)
    {c : ℝ} (hf0 : ‖fderiv ℝ f 0‖ < c) (hc : c ≤ 1) :
    ∃ r q : ℝ, 0 < r ∧ 0 ≤ q ∧ q < c ∧
      (∀ x ∈ closedBall (0 : E) r, ContDiffAt ℝ ∞ u x) ∧
      (∀ x ∈ closedBall (0 : E) r, ‖fderiv ℝ f x‖ ≤ q) ∧
      Set.MapsTo f (closedBall 0 r) (closedBall 0 r) ∧ Set.MapsTo f (ball 0 r) (ball 0 r) := by
  obtain ⟨q, hq, hqc⟩ := exists_between hf0
  have hq0 := (norm_nonneg (fderiv ℝ f 0)).trans hq.le
  have hq1 := hqc.le.trans hc
  have hnear : {x : E | ContDiffAt ℝ ∞ u x ∧ ‖fderiv ℝ f x‖ < q} ∈ 𝓝 (0 : E) :=
    hu.and (((hf.continuous_fderiv (by simp)).norm.tendsto 0).eventually (gt_mem_nhds hq))
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  have h0 : (0 : E) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have hder (x : E) (hx : x ∈ closedBall 0 r) : ‖fderiv ℝ f x‖ ≤ q := (hball hx).2.le
  have hcon (x : E) (hx : x ∈ closedBall 0 r) : ‖f x‖ ≤ ‖x‖ := by
    have h := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hf.differentiable (by simp) y) hder h0 hx
    rw [hfix, sub_zero, sub_zero] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg x) hq1)
  have hmap : Set.MapsTo f (closedBall 0 r) (closedBall 0 r) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact (hcon x hx).trans (by simpa only [mem_closedBall, dist_zero_right] using hx)
  refine ⟨r, q, hr, hq0, hqc, fun _ hx => (hball hx).1, hder, hmap, ?_⟩
  intro x hx
  rw [mem_ball, dist_zero_right]
  exact (hcon x (ball_subset_closedBall hx)).trans_lt
    (by simpa only [mem_ball, dist_zero_right] using hx)

/-- Shrink the chart until the derivative is uniformly contracting. A closed
ball supplies compactness for the derivative estimates, and its interior
is a forward invariant open chart for the differentiable limit theorem. -/
theorem local_taylor_estimates [ProperSpace E] (hf : ContDiff ℝ ∞ f)
    (hu : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ u x) (hfix : f 0 = 0)
    {c : ℝ} (hf0 : ‖fderiv ℝ f 0‖ < c) (hc : c ≤ 1)
    {d : ℕ} (hflat : ∀ j < d, iteratedFDeriv ℝ j (jetTaylorError f T u 0) 0 = 0) :
    ∃ S : Set E, IsOpen S ∧ (0 : E) ∈ S ∧ Set.MapsTo f S S ∧ ContDiffOn ℝ ∞ u S ∧
      ∃ D : ℕ → ℝ, ∀ k n x, x ∈ S →
        ‖iteratedFDeriv ℝ k (jetTaylorError f T u n) x‖ ≤ D k * (c ^ d) ^ n := by
  obtain ⟨r, q, hr, hq0, hqc, hu', hder, hmap, hopen⟩ :=
    exists_contracting_chart hf hu hfix hf0 hc
  have h0 : (0 : E) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have hsm (x : E) (_ : x ∈ closedBall 0 r) : ContDiffAt ℝ ∞ f x := hf.contDiffAt
  obtain ⟨B, hB, hb⟩ := iterate_derivative_bounds
    (isCompact_closedBall (0 : E) r) (convex_closedBall _ _) h0 hsm hmap hfix hq0 hqc hc hder
  obtain ⟨D, hd⟩ := jetTaylorError_derivative_bounds
    (isCompact_closedBall (0 : E) r) (convex_closedBall _ _) h0 hsm hmap hu'
    hflat (hq0.trans hqc.le) hc hB hb
  refine ⟨ball 0 r, isOpen_ball, mem_ball_self hr, hopen, ?_, D, ?_⟩
  · exact fun x hx => (hu' x (ball_subset_closedBall hx)).contDiffWithinAt
  · exact fun k n x hx => hd k n x (ball_subset_closedBall hx)

/-- A finite Taylor identity and a spectral gap suffice for the embedding
conclusion. The assumptions on the representation are stated in operator
norms so that no choice of basis or normal form enters the argument. -/
theorem exists_jet_embedding_of_finite_order [ProperSpace E] [CompleteSpace V]
    (f : E ≃ₜ E) (T : V ≃L[ℝ] V) (u : E → V) (hf : ContDiff ℝ ∞ f)
    (hfi : Differentiable ℝ f.symm) (hfix : f 0 = 0)
    (hconv : ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 0))
    (hu : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ u x) (hu0 : u 0 = 0)
    {L : V →L[ℝ] E} (hL : LeftInverse L (fderiv ℝ u 0))
    {d : ℕ} (hd : 1 < d)
    (hflat : ∀ j < d, iteratedFDeriv ℝ j (jetTaylorError f T u 0) 0 = 0)
    (hT : Tendsto (fun n : ℕ => ‖(T ^ n).toContinuousLinearMap‖) atTop (𝓝 0))
    {c C s : ℝ} (hf0 : ‖fderiv ℝ f 0‖ < c) (hc : c ≤ 1)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hgap : s * c ^ d < 1)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖) :
    ∃ J : E → V, IsJetLimit f T u J ∧ J 0 = 0 ∧ Semiconj J f T ∧
      ContDiff ℝ ∞ J ∧ HasFDerivAt J (fderiv ℝ u 0) 0 ∧
      (∀ x, Injective (fderiv ℝ J x)) ∧ IsClosedEmbedding J ∧
      ∃ K : V → E, ContDiffAt ℝ ∞ K (J 0) ∧ HasFDerivAt K L (J 0) ∧
        ∀ᶠ x in 𝓝 (0 : E), K (J x) = x := by
  obtain ⟨S, hS, h0, hmap, hus, D, hdef⟩ := local_taylor_estimates hf hu hfix hf0 hc hflat
  have hf' := (hf.differentiable (by simp) 0).hasFDerivAt
  have hu' := (hu.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hlin := linear_intertwining_of_jet hfix hf' hu' (hflat 1 hd)
  have hc0 := (norm_nonneg (fderiv ℝ f 0)).trans hf0.le
  exact exists_jet_embedding f T u hS h0 hmap hf hfi hconv hus hfix hu0 hf' hu'
    hlin hL hT hC hs (pow_nonneg hc0 d) hgap hinv hdef

end SmoothDynamics.RankOne
