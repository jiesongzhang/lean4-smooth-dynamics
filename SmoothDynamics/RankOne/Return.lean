/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetCovariance
public import SmoothDynamics.RankOne.JetGrowth
public import SmoothDynamics.RankOne.Separation
public import SmoothDynamics.RankOne.Plaque
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# A wall projection from finite Taylor data

Here the input is a contracting return in global leaf coordinates,
the projected finite Taylor data, and a model in parameter coordinates.
The chart change is only required to be Hölder at small scales. Covariance
is deduced from finite vanishing at the origin, even though the individual
maps along the wall need not be contractions.

The data do not include a jet limit, a smooth retraction, or a bound on
the derivatives of the maps along the wall.
-/

@[expose] public section

open Function Filter Metric Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

universe uE

variable {E V : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Finite Taylor compatibility on the retained component. The index
`d` denotes the degree of the jet plus one. -/
structure ReturnJet (f : E ≃ₜ E) (T : V ≃L[ℝ] V) (u : E → V)
    (d : ℕ) (c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  inverse : Differentiable ℝ f.symm
  fixed : f 0 = 0
  attracts : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0)
  germ : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ u x
  center : u 0 = 0
  split : ∃ L : V →L[ℝ] E, LeftInverse L (fderiv ℝ u 0)
  order : 1 < d
  flat : ∀ j < d, iteratedFDeriv ℝ j (jetTaylorError f T u 0) 0 = 0
  derivative : ‖fderiv ℝ f 0‖ < c
  rate : c ≤ 1
  contracting : gelfandRadius T.toContinuousLinearMap < 1
  gap : gelfandRadius T.symm.toContinuousLinearMap * c ^ d < 1

variable {f : E ≃ₜ E} {T : V ≃L[ℝ] V} {u J : E → V} {c θ : ℝ} {d : ℕ}

/-- A proper smooth immersion with smooth left inverse germ and the
renormalized limit formula. -/
theorem ReturnJet.realize [ProperSpace E] [CompleteSpace V] (h : ReturnJet f T u d c) :
    ∃ J : E → V, IsJetLimit f T u J ∧ J 0 = 0 ∧ Semiconj J f T ∧
      ContDiff ℝ ∞ J ∧ HasFDerivAt J (fderiv ℝ u 0) 0 ∧
      (∀ x, Injective (fderiv ℝ J x)) ∧ IsClosedEmbedding J ∧
      ∃ K : V → E, ContDiffAt ℝ ∞ K (J 0) ∧ ∀ᶠ x in 𝓝 (0 : E), K (J x) = x := by
  obtain ⟨L, hL⟩ := h.split
  have hc := (norm_nonneg (fderiv ℝ f 0)).trans_lt h.derivative
  obtain ⟨C, s, hC, hs, hg, hi⟩ := jet_inverse_gap (T := T) (pow_pos hc d) h.gap
  obtain ⟨j, hj, hj0, hs', hjc, hjd, hji, hjp, k, hk, _, hk'⟩ :=
    exists_jet_embedding_of_finite_order f T u h.smooth h.inverse h.fixed h.attracts
      h.germ h.center hL h.order h.flat (jet_power_decay (T := T) h.contracting)
      h.derivative h.rate hC hs hg hi
  exact ⟨j, hj, hj0, hs', hjc, hjd, hji, hjp, k, hk, hk'⟩

/-- The action on retained jets is already exact on the limiting map. -/
theorem ReturnJet.covariance [ProperSpace E] (h : ReturnJet f T u d c)
    (hJ : IsJetLimit f T u J) {k : E → E} {L : V →L[ℝ] V}
    (hk : Semiconj k f f) (hL : Semiconj L T T)
    (hg : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ (u ∘ k - L ∘ u) x)
    (hv : ∀ j < d, iteratedFDeriv ℝ j (u ∘ k - L ∘ u) 0 = 0) :
    Semiconj J k L := by
  have hc := (norm_nonneg (fderiv ℝ f 0)).trans_lt h.derivative
  obtain ⟨C, s, hC, hs, hgap, hi⟩ := jet_inverse_gap (T := T) (pow_pos hc d) h.gap
  intro x
  exact hJ.intertwines_of_finite_order hJ k L hk hL h.smooth h.fixed h.attracts
    h.derivative h.rate hg hv hC hs hgap hi x

variable {X : Type*} [NormedAddCommGroup X]

/-- Composition with a smooth map only changes the local constant. -/
theorem local_holder_postcomp {h : X → E} (h0 : h 0 = 0) (hct : ContinuousAt h 0)
    (hc : ContDiff ℝ ∞ J)
    {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hl : ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖h x - h y‖ ≤ L * ‖x - y‖ ^ θ) :
    ∃ B t : ℝ, 0 ≤ B ∧ 0 < t ∧ ∀ x y : X, ‖x‖ ≤ t → ‖y‖ ≤ t →
      ‖J (h x) - J (h y)‖ ≤ B * ‖x - y‖ ^ θ := by
  let K := ‖fderiv ℝ J 0‖ + 1
  have hK : ‖fderiv ℝ J 0‖ < K := lt_add_one _
  have hk := (norm_nonneg (fderiv ℝ J 0)).trans hK.le
  have hp : {z : E | ‖fderiv ℝ J z‖ < K} ∈ 𝓝 (0 : E) :=
    ((hc.continuous_fderiv (by simp)).norm.tendsto 0).eventually (gt_mem_nhds hK)
  obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.mem_iff.mp hp
  have hder (z : E) (hz : z ∈ closedBall 0 ε) : ‖fderiv ℝ J z‖ ≤ K := by
    have hz' : ‖fderiv ℝ J z‖ < K := hb hz
    exact hz'.le
  have hpre : h ⁻¹' closedBall 0 ε ∈ 𝓝 (0 : X) :=
    hct.preimage_mem_nhds (by rw [h0]; exact closedBall_mem_nhds _ hε)
  obtain ⟨δ, hδ, hd⟩ := nhds_basis_closedBall.mem_iff.mp hpre
  have hin (x : X) (hx : ‖x‖ ≤ min r δ) : h x ∈ closedBall (0 : E) ε := by
    have hx' : x ∈ closedBall 0 δ := by
      rw [mem_closedBall, dist_zero_right]
      exact hx.trans (min_le_right _ _)
    exact hd hx'
  refine ⟨K * L, min r δ, mul_nonneg hk hL, lt_min hr hδ, fun x y hx hy ↦ ?_⟩
  rw [mul_assoc]
  exact ((convex_closedBall (0 : E) ε).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hc.differentiable (by simp) z) hder
    (hin y hy) (hin x hx)).trans (mul_le_mul_of_nonneg_left
      (hl x y (le_min_iff.mp hx).1 (le_min_iff.mp hy).1) hk)

/-- Pass from a Hölder estimate on one ball to all of the model space.
The model contraction may have a prefactor larger than one. -/
theorem ReturnJet.growth (hj : ReturnJet f T u d c)
    (hz : J 0 = 0) (he : Semiconj J f T) (hjc : ContDiff ℝ ∞ J)
    {A : X → X} {h : X → E} (h0 : h 0 = 0) (hct : ContinuousAt h 0)
    (hA : A 0 = 0) (hconj : Semiconj h A f)
    {B q L r : ℝ} (hB : 0 ≤ B) (hq : 0 < q) (hq' : q < 1)
    (hdec : ∀ n x y, ‖A^[n] x - A^[n] y‖ ≤ B * q ^ n * ‖x - y‖)
    (hr : 0 < r) (hL : 0 ≤ L) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖h x - h y‖ ≤ L * ‖x - y‖ ^ θ) :
    ∃ (m : ℕ) (M : ℝ), PolynomialHolder (J ∘ h) M θ m := by
  have hc := (norm_nonneg (fderiv ℝ f 0)).trans_lt hj.derivative
  obtain ⟨C, s, hC, hs, _, hi⟩ := jet_inverse_gap (T := T) (pow_pos hc d) hj.gap
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt s ((one_lt_inv₀ hq).mpr hq')
  obtain ⟨K, t, hK, ht, hl'⟩ := local_holder_postcomp h0 hct hjc hr hL hl
  have hJ0 : (J ∘ h) 0 = 0 := by rw [comp_apply, h0, hz]
  exact ⟨m, polynomialHolder_of_contraction hA hJ0 (he.comp_left hconj)
    hB hq hq' hdec hC hs hm.le hi hK hθ hθ' ht hl'⟩

/-- Smoothness of the transported endpoint map at the center of an interval plaque.
The parameter space `X` models the interval subgroup, `Y` is the interval plaque
in smooth coordinates and `E` is the entire stable leaf. Only the interval
requires wall estimates. The change of coordinates need only be locally Hölder. -/
theorem smooth_wall_of_finite_jets [ProperSpace E] [FiniteDimensional ℝ V]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hj : ReturnJet f T u d c)
    (A : X → X) (h : X ≃ₜ Y) (h0 : h 0 = 0) (hA : A 0 = 0)
    (i : Y → E) (b : E → Y) (hi0 : i 0 = 0)
    (his : ContDiffAt ℝ ∞ i 0) (hbs : ContDiffAt ℝ ∞ b 0)
    (hbi : ∀ᶠ z in 𝓝 (0 : Y), b (i z) = z)
    (hconj : Semiconj (i ∘ h) A f)
    {B q L r : ℝ} (hB : 0 ≤ B) (hq : 0 < q) (hq' : q < 1)
    (hdec : ∀ n x y, ‖A^[n] x - A^[n] y‖ ≤ B * q ^ n * ‖x - y‖)
    (hr : 0 < r) (hL : 0 ≤ L) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖i (h x) - i (h y)‖ ≤ L * ‖x - y‖ ^ θ)
    (π : X → X) (hp : ContinuousAt π 0) (hp0 : π 0 = 0)
    (D : ℕ → X ≃ X) (k : ℕ → E → E) (S : ℕ → V ≃L[ℝ] V)
    (hh : ∀ n, Semiconj (i ∘ h) (D n) (k n))
    (hk : ∀ n, Semiconj (k n) f f)
    (hs : ∀ n, Semiconj (S n) T T)
    (hg : ∀ n, ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ (u ∘ k n - S n ∘ u) x)
    (hv : ∀ n j, j < d → iteratedFDeriv ℝ j (u ∘ k n - S n ∘ u) 0 = 0)
    (hcomm : ∀ n x, D n (π x) = π (D n x))
    (e : ℕ) (hend : ∀ x, ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      ‖D n (π x)‖ + ‖(D n).symm (π x)‖ ≤ M * (1 + (n : ℝ)) ^ e)
    (hfast : ∀ x, ∃ C t : ℝ, 0 ≤ C ∧ 0 ≤ t ∧ t < 1 ∧
      ∀ n, ‖D n x - D n (π x)‖ ≤ C * t ^ n) :
    ContDiffAt ℝ ∞ (transportRetraction h π) 0 := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨j, hJ, hz, he, hc, _, _, _, K, hK, hi⟩ := hj.realize
  have hi' : ContDiffAt ℝ ∞ i (h 0) := by rw [h0]; exact his
  have hic : ContinuousAt (i ∘ h) 0 := hi'.continuousAt.comp h.continuous.continuousAt
  have hih : (i ∘ h) 0 = 0 := by rw [comp_apply, h0, hi0]
  obtain ⟨m, M, hpoly⟩ :=
    hj.growth (J := j) (h := i ∘ h) (A := A) hz he hc hih hic hA hconj
      hB hq hq' hdec hr hL hθ hθ' hl
  have hin : Tendsto i (𝓝 0) (𝓝 0) := by simpa only [hi0] using his.continuousAt.tendsto
  have hji : ContDiffAt ℝ ∞ (j ∘ i) 0 := hc.contDiffAt.comp 0 his
  have hbK : ContDiffAt ℝ ∞ (b ∘ K) ((j ∘ i) 0) := by
    have hK0 : K (j 0) = 0 := hi.self_of_nhds
    rw [comp_apply, hi0]
    have hb : ContDiffAt ℝ ∞ b (K (j 0)) := by rw [hK0]; exact hbs
    exact hb.comp (j 0) hK
  have hiK : ∀ᶠ z in 𝓝 (0 : Y), (b ∘ K) ((j ∘ i) z) = z := by
    filter_upwards [hin.eventually hi, hbi] with z hz' hz''
    exact (congrArg b hz').trans hz''
  refine smooth_transport_of_wall (J := j ∘ i) (K := b ∘ K) h h0 π hp hp0 hji hbK hiK hpoly D
    (fun n ↦ (S n).toLinearEquiv) e ?_ hcomm hend hfast
  intro n x
  have hcov := hj.covariance (L := (S n).toContinuousLinearMap) hJ (hk n)
    (hs n) (hg n) (hv n)
  exact ((hcov.comp_left (hh n)) x).symm

end SmoothDynamics.RankOne
