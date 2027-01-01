/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.WallReturn
import Mathlib.Tactic.Choose

/-!
# Passing to a long return

The spectral radius condition on the derivative is independent of the
choice of norm in a finite-dimensional leaf chart. Pass to a long
return in the same chart. The model contraction rate changes, while
the wall sequence and its two endpoint estimates stay unchanged.
-/

@[expose] public section

open Function Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

/-- The forward and inverse maps of the iterated return are the
corresponding iterates in the two time directions. -/
def returnIterate {M : Type*} [TopologicalSpace M] (f : M ≃ₜ M) (m : ℕ) : M ≃ₜ M where
  toFun := f^[m]
  invFun := f.symm^[m]
  left_inv := LeftInverse.iterate (g := ⇑f.symm) (f := ⇑f) f.symm_apply_apply m
  right_inv := RightInverse.iterate (g := ⇑f.symm) (f := ⇑f) f.apply_symm_apply m
  continuous_toFun := f.continuous.iterate m
  continuous_invFun := f.symm.continuous.iterate m

/-- Attraction persists on each positive arithmetic subsequence. -/
theorem attracts_iterate {M : Type*} [TopologicalSpace M] {f : M → M} {p : M}
    (ha : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 p)) {m : ℕ} (hm : 0 < m)
    (x : M) : Tendsto (fun n ↦ (f^[m])^[n] x) atTop (𝓝 p) := by
  simpa only [Function.comp_def, iterate_mul] using
    (ha x).comp (strictMono_mul_left_of_pos hm).tendsto_atTop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness of an iterate, applied to both time directions. -/
theorem smooth_return_iterate {f : E → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ f^[m] := by
  induction m with
  | zero => exact contDiff_id
  | succ m ih => exact ih.comp hf

/-- A spectral gap at a fixed point gives strict contraction of the
derivative of every sufficiently long return in the original norm. -/
theorem eventually_contracting_derivative {f : E → E} {p : E} (hf : DifferentiableAt ℝ f p)
    (hp : f p = p) (hc : gelfandRadius (fderiv ℝ f p) < 1) :
    ∀ᶠ m : ℕ in atTop, ‖fderiv ℝ f^[m] p‖ < 1 := by
  filter_upwards [(tendsto_gelfandRadius _).eventually_lt_const hc] with m hm
  rw [(hf.hasFDerivAt.iterate hp m).fderiv]
  exact lt_of_not_ge fun h ↦ hm.not_ge (Real.one_le_rpow h (by positivity))

variable {X Y : Type*} [FiniteDimensional ℝ E] [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {θ : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem extension_of_projection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {J : E → V} {K : V → E} {z : X → E} {π : X → X}
    (hsm : ContDiff ℝ ∞ J) (hJ0 : J 0 = 0)
    (hK : ContDiffAt ℝ ∞ K (J 0)) (hKJ : ∀ᶠ y in 𝓝 (0 : E), K (J y) = y)
    (hz : z 0 = 0) (hct : ContinuousAt z 0) (hp : ContinuousAt π 0) (hp0 : π 0 = 0)
    (P : V →ₗ[ℝ] V) (hP : ∀ x, P (J (z x)) = J (z (π x))) :
    ∃ R : E → E, ContDiffAt ℝ ∞ R 0 ∧ R 0 = 0 ∧ ∀ᶠ x in 𝓝 (0 : X), R (z x) = z (π x) := by
  let R := P.toContinuousLinearMap ∘ J
  have hR : ContDiff ℝ ∞ R := P.toContinuousLinearMap.contDiff.comp hsm
  have hR0 : R 0 = J 0 := by simp only [R, comp_apply, hJ0, map_zero]
  have hK' : ContDiffAt ℝ ∞ K (R 0) := hR0.symm ▸ hK
  refine ⟨K ∘ R, hK'.comp 0 hR.contDiffAt, ?_, ?_⟩
  · rw [comp_apply, hR0]
    exact hKJ.self_of_nhds
  have ht : Tendsto (z ∘ π) (𝓝 0) (𝓝 0) := by
    have h₁ : Tendsto π (𝓝 0) (𝓝 0) := by simpa only [hp0] using hp.tendsto
    have h₂ : Tendsto z (𝓝 0) (𝓝 0) := by simpa only [hz] using hct.tendsto
    exact h₂.comp h₁
  filter_upwards [ht.eventually hKJ] with x hx
  exact (congrArg K (hP x)).trans hx

/-- The wall projection extends near the center to a smooth map on the
ambient stable leaf. Its restriction has the prescribed values even
when the parametrization of the parent plaque has no smooth inverse. -/
theorem exists_wall_extension_of_spectral_return (f : E ≃ₜ E)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm) (hf0 : f 0 = 0)
    (ha : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0))
    (hc : gelfandRadius (fderiv ℝ f 0) < 1)
    (A : X → X) (z : X → E) (hz : z 0 = 0) (hct : ContinuousAt z 0)
    (hA : A 0 = 0) (hconj : Semiconj z A f)
    {B q L r : ℝ} (hB : 0 ≤ B) (hq : 0 < q) (hq' : q < 1)
    (hdec : ∀ n x y, ‖A^[n] x - A^[n] y‖ ≤ B * q ^ n * ‖x - y‖)
    (hr : 0 < r) (hL : 0 ≤ L) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖z x - z y‖ ≤ L * ‖x - y‖ ^ θ)
    (π : X → X) (hp : ContinuousAt π 0) (hp0 : π 0 = 0)
    (D : ℕ → X ≃ X) (k : ℕ → E ≃ₜ E)
    (hs : ∀ n, ContDiff ℝ ∞ (k n)) (hi : ∀ n, ContDiff ℝ ∞ (k n).symm)
    (hh : ∀ n, Semiconj z (D n) (k n))
    (hk : ∀ n, Semiconj (k n) f f)
    (hcomm : ∀ n x, D n (π x) = π (D n x))
    (e : ℕ) (hend : ∀ x, ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      ‖D n (π x)‖ + ‖(D n).symm (π x)‖ ≤ M * (1 + (n : ℝ)) ^ e)
    (hfast : ∀ x, ∃ C t : ℝ, 0 ≤ C ∧ 0 ≤ t ∧ t < 1 ∧
      ∀ n, ‖D n x - D n (π x)‖ ≤ C * t ^ n) :
    ∃ R : E → E, ContDiffAt ℝ ∞ R 0 ∧ R 0 = 0 ∧ ∀ᶠ x in 𝓝 (0 : X), R (z x) = z (π x) := by
  have hdf := hf.differentiable (by simp) 0
  obtain ⟨m, hm, hfm⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventually_contracting_derivative hdf hf0 hc)).exists
  have hdec' (n : ℕ) (x y : X) :
      ‖(A^[m])^[n] x - (A^[m])^[n] y‖ ≤ B * (q ^ m) ^ n * ‖x - y‖ := by
    rw [← iterate_mul, ← pow_mul]
    exact hdec (m * n) x y
  obtain ⟨d, c, U, T, u, hj, hk'⟩ := exists_return_data (returnIterate f m)
    (smooth_return_iterate hf m) (smooth_return_iterate hfi m) (iterate_fixed hf0 m)
    (attracts_iterate ha hm) hfm
  let : FiniteDimensional ℝ U := FiniteDimensional.trans ℝ ℂ U
  let : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  obtain ⟨J, hJ, hJ0, he, hsm, _, _, _, K, hK, hKJ⟩ := hj.realize
  obtain ⟨a, C, hpoly⟩ := hj.growth (J := J) (h := z) (A := A^[m])
    hJ0 he hsm hz hct (iterate_fixed hA m) (hconj.iterate_right m)
    hB (pow_pos hq m) (pow_lt_one₀ hq.le hq' hm.ne') hdec' hr hL hθ hθ' hl
  choose S hS hg hv using fun n : ℕ ↦ hk' (k n) (hs n) (hi n) ((hk n).iterate_right m)
  have hcov (n : ℕ) (x : X) : S n (J (z x)) = J (z (D n x)) := by
    have h := hj.covariance (L := (S n).toContinuousLinearMap) hJ ((hk n).iterate_right m)
      (hS n) (Eventually.of_forall fun _ ↦ (hg n).contDiffAt) (hv n)
    exact ((h.comp_left (hh n)) x).symm
  obtain ⟨P, _, _, _, _, hP⟩ := wall_projection hpoly π D (fun n ↦ (S n).toLinearEquiv)
    e hcov hcomm hend hfast
  exact extension_of_projection hsm hJ0 hK hKJ hz hct hp hp0 P hP

/-- Smoothness of the transported wall retraction under a spectral
condition on the return derivative. The operator norm may exceed one. -/
theorem smooth_wall_of_spectral_return (f : E ≃ₜ E)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm) (hf0 : f 0 = 0)
    (ha : ∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0))
    (hc : gelfandRadius (fderiv ℝ f 0) < 1)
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
    (D : ℕ → X ≃ X) (k : ℕ → E ≃ₜ E)
    (hs : ∀ n, ContDiff ℝ ∞ (k n)) (hi : ∀ n, ContDiff ℝ ∞ (k n).symm)
    (hh : ∀ n, Semiconj (i ∘ h) (D n) (k n))
    (hk : ∀ n, Semiconj (k n) f f)
    (hcomm : ∀ n x, D n (π x) = π (D n x))
    (e : ℕ) (hend : ∀ x, ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      ‖D n (π x)‖ + ‖(D n).symm (π x)‖ ≤ M * (1 + (n : ℝ)) ^ e)
    (hfast : ∀ x, ∃ C t : ℝ, 0 ≤ C ∧ 0 ≤ t ∧ t < 1 ∧
      ∀ n, ‖D n x - D n (π x)‖ ≤ C * t ^ n) :
    ContDiffAt ℝ ∞ (transportRetraction h π) 0 := by
  have hdf := hf.differentiable (by simp) 0
  obtain ⟨m, hm, hfm⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventually_contracting_derivative hdf hf0 hc)).exists
  have hdec' (n : ℕ) (x y : X) :
      ‖(A^[m])^[n] x - (A^[m])^[n] y‖ ≤ B * (q ^ m) ^ n * ‖x - y‖ := by
    rw [← iterate_mul, ← pow_mul]
    exact hdec (m * n) x y
  exact smooth_wall_of_contracting_return (returnIterate f m)
    (smooth_return_iterate hf m) (smooth_return_iterate hfi m) (iterate_fixed hf0 m)
    (attracts_iterate ha hm) hfm A^[m] h h0 (iterate_fixed hA m) i b hi0 his hbs hbi
    (hconj.iterate_right m) hB (pow_pos hq m) (pow_lt_one₀ hq.le hq' hm.ne') hdec'
    hr hL hθ hθ' hl π hp hp0 D k hs hi hh (fun n ↦ (hk n).iterate_right m) hcomm e hend hfast

end SmoothDynamics.RankOne
