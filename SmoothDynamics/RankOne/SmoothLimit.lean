/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Interpolation
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passing uniform derivative bounds to limits

Apply the scale estimate to the difference of two members of a sequence.
Uniform convergence of the values and a common second derivative bound
give uniform convergence of the derivatives on a smaller ball. Applying
this argument successively to the derivatives proves smoothness of the
limit and transfers each original bound with the same constant.
-/

@[expose] public section

open Metric Filter
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {R K : ℝ}
  {f : ℕ → E → F} {g : E → F}

/-- Curvature and the Cauchy property for the values control the first
derivatives uniformly on the concentric ball of half the radius. -/
theorem uniformCauchySeqOn_fderiv (hR : 0 < R) (hK : 0 ≤ K)
    (hf : ∀ n, ∀ y ∈ ball x R, ContDiffAt ℝ ∞ (f n) y)
    (htop : ∀ n, ∀ y ∈ ball x R, ‖iteratedFDeriv ℝ 2 (f n) y‖ ≤ K)
    (hlim : UniformCauchySeqOn f atTop (ball x R)) :
    UniformCauchySeqOn (fun n => fderiv ℝ (f n)) atTop (ball x (R / 2)) := by
  refine Metric.uniformCauchySeqOn_iff.mpr ?_
  intro ε hε
  let h := min (R / 2) (ε / (4 * (K + 1)))
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hhR : h ≤ R / 2 := min_le_left _ _
  have hsmall : h * (4 * (K + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 4 * (K + 1))).mp (min_le_right _ _)
  let δ := ε * h / 8
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hlim δ hδ
  refine ⟨N, ?_⟩
  intro m hm n hn y hy
  have hsub : closedBall y h ⊆ ball x R := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball] at hy ⊢
    linarith only [hz, hy, hhR, dist_triangle z y x]
  have hinc : ∀ z ∈ closedBall y h, ‖(f m - f n) z‖ ≤ δ := by
    intro z hz
    have hi := (hN m hm n hn z (hsub hz)).le
    rw [dist_eq_norm] at hi
    exact hi
  have hy' : y ∈ closedBall y h := mem_closedBall_self hh.le
  have hdiff (z : E) (hz : z ∈ closedBall y h) : ContDiffAt ℝ ∞ (f m - f n) z :=
    (hf m z (hsub hz)).sub (hf n z (hsub hz))
  have hbound : ‖fderiv ℝ (f m - f n) y‖ ≤ (2 * δ + 2 * K * h * h) / h := by
    refine fderiv_bound_at_scale hh (by positivity : 0 ≤ 2 * K) (by positivity : 0 ≤ 2 * δ)
      (fun z hz => (hdiff z hz).differentiableAt (by simp))
      (fun z hz => ((hdiff z hz).fderiv_right (m := 1) (by simp)).differentiableAt_one) ?_ ?_
    · intro z hz
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv,
        iteratedFDeriv_sub_apply (i := 2) ((hf m z (hsub hz)).of_le (by simp))
          ((hf n z (hsub hz)).of_le (by simp)), two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (htop m _ (hsub hz)) (htop n _ (hsub hz)))
    · intro z hz
      have hz' : z ∈ closedBall y h := by rw [mem_closedBall, dist_eq_norm, hz]
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hinc z hz') (hinc y hy'))
  rw [dist_eq_norm, ← fderiv_sub ((hf m y (hsub hy')).differentiableAt (by simp))
    ((hf n y (hsub hy')).differentiableAt (by simp))]
  refine hbound.trans_lt ((div_lt_iff₀ hh).mpr ?_)
  dsimp only [δ]
  linarith only [mul_le_mul_of_nonneg_right hsmall hh.le, mul_pos hε hh, sq_nonneg h]

variable [CompleteSpace F]

/-- The limit is differentiable and its derivative is the uniform limit
of the derivatives on a smaller ball. -/
theorem uniform_limit_fderiv (hR : 0 < R) (hK : 0 ≤ K)
    (hf : ∀ n, ∀ y ∈ ball x R, ContDiffAt ℝ ∞ (f n) y)
    (htop : ∀ n, ∀ y ∈ ball x R, ‖iteratedFDeriv ℝ 2 (f n) y‖ ≤ K)
    (hlim : TendstoUniformlyOn f g atTop (ball x R)) :
    (∀ y ∈ ball x (R / 2), DifferentiableAt ℝ g y) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ g) atTop (ball x (R / 2)) := by
  have hsub : ball x (R / 2) ⊆ ball x R := ball_subset_ball (by linarith)
  have hc := uniformCauchySeqOn_fderiv hR hK hf htop hlim.uniformCauchySeqOn
  have hpt : ∀ y, ∃ A : E →L[ℝ] F, y ∈ ball x (R / 2) →
      Tendsto (fun n => fderiv ℝ (f n) y) atTop (𝓝 A) := by
    intro y
    by_cases hy : y ∈ ball x (R / 2)
    · obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hy)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose D hD using hpt
  have hd := hc.tendstoUniformlyOn_of_tendsto (f := D) hD
  have hder : ∀ y ∈ ball x (R / 2), HasFDerivAt g (D y) y := by
    intro y hy
    exact hasFDerivAt_of_tendstoUniformlyOn (f := f) isOpen_ball hd
      (fun n z hz => ((hf n z (hsub hz)).differentiableAt (by simp)).hasFDerivAt)
      (fun z hz => hlim.tendsto_at (hsub hz)) hy
  exact ⟨fun y hy => (hder y hy).differentiableAt,
    hd.congr_right (fun y hy => (hder y hy).fderiv.symm)⟩

/-- A local uniform limit with uniform positive-order derivative bounds
is `C^j` at the center. The derivative norms converge at that point. -/
theorem uniform_limit_at_order (j : ℕ) (hR : 0 < R)
    (hf : ∀ n, ∀ y ∈ ball x R, ContDiffAt ℝ ∞ (f n) y)
    (hb : ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n, ∀ y ∈ ball x R, ‖iteratedFDeriv ℝ k (f n) y‖ ≤ C)
    (hlim : TendstoUniformlyOn f g atTop (ball x R)) :
    ContDiffAt ℝ j g x ∧ Tendsto (fun n => ‖iteratedFDeriv ℝ j (f n) x‖) atTop
      (𝓝 ‖iteratedFDeriv ℝ j g x‖) := by
  induction j generalizing F R with
  | zero =>
    obtain ⟨K, hK, htop⟩ := hb 2 (by decide)
    obtain ⟨hdiff, _⟩ := uniform_limit_fderiv hR hK hf htop hlim
    constructor
    · rw [Nat.cast_zero, contDiffAt_zero]
      refine ⟨ball x (R / 2), isOpen_ball.mem_nhds (mem_ball_self (by positivity)), ?_⟩
      exact fun y hy => (hdiff y hy).continuousAt.continuousWithinAt
    · simpa only [norm_iteratedFDeriv_zero] using (hlim.tendsto_at (mem_ball_self hR)).norm
  | succ j ih =>
    obtain ⟨K, hK, htop⟩ := hb 2 (by decide)
    obtain ⟨hdiff, hlim'⟩ := uniform_limit_fderiv hR hK hf htop hlim
    have hsub : ball x (R / 2) ⊆ ball x R := ball_subset_ball (by linarith)
    have hf' : ∀ n, ∀ y ∈ ball x (R / 2), ContDiffAt ℝ ∞ (fderiv ℝ (f n)) y :=
      fun n y hy => (hf n y (hsub hy)).fderiv_right (by simp)
    have hb' : ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ y ∈ ball x (R / 2),
        ‖iteratedFDeriv ℝ k (fderiv ℝ (f n)) y‖ ≤ C := by
      intro k _
      obtain ⟨C, hC, hbound⟩ := hb (k + 1) (Nat.succ_pos k)
      refine ⟨C, hC, ?_⟩
      intro n y hy
      rw [norm_iteratedFDeriv_fderiv]
      exact hbound n y (hsub hy)
    obtain ⟨hs, ht⟩ := ih (F := E →L[ℝ] F) (R := R / 2)
      (f := fun n => fderiv ℝ (f n)) (g := fderiv ℝ g) (half_pos hR) hf' hb' hlim'
    constructor
    · rw [Nat.cast_succ]
      exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fderiv ℝ g,
        ⟨ball x (R / 2), isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)),
          fun y hy => (hdiff y hy).hasFDerivAt⟩, hs⟩
    · simpa only [norm_iteratedFDeriv_fderiv] using ht

/-- Smoothness and preservation of all positive-order bounds for limits
that are uniform on a neighborhood of each point of `s`. -/
theorem smooth_limit_with_bounds {s : Set E} {C : ℕ → ℝ}
    (hf : ∀ n, ∀ y ∈ s, ContDiffAt ℝ ∞ (f n) y)
    (hb : ∀ k, 0 < k → ∀ n, ∀ y ∈ s, ‖iteratedFDeriv ℝ k (f n) y‖ ≤ C k)
    (hlim : ∀ y ∈ s, ∃ ρ : ℝ, 0 < ρ ∧ ball y ρ ⊆ s ∧
      TendstoUniformlyOn f g atTop (ball y ρ)) :
    ∀ y ∈ s, ContDiffAt ℝ ∞ g y ∧ ∀ k, 0 < k → ‖iteratedFDeriv ℝ k g y‖ ≤ C k := by
  intro y hy
  obtain ⟨ρ, hρ, hsub, ht⟩ := hlim y hy
  have hloc (j : ℕ) := uniform_limit_at_order j hρ
    (fun n z hz => hf n z (hsub hz))
    (fun k hk => ⟨C k, (norm_nonneg (iteratedFDeriv ℝ k (f 0) y)).trans (hb k hk 0 y hy),
      fun n z hz => hb k hk n z (hsub hz)⟩) ht
  refine ⟨contDiffAt_infty.mpr (fun j => (hloc j).1), ?_⟩
  intro k hk
  exact le_of_tendsto (hloc k).2 (Eventually.of_forall fun n => hb k hk n y hy)

end SmoothDynamics.RankOne
