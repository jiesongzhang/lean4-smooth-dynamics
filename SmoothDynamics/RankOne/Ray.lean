/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HigherAbsorption
public import SmoothDynamics.RankOne.Rescaling
public import SmoothDynamics.RankOne.Splitting
public import SmoothDynamics.RankOne.Radius
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivative decay on a single contracting ray

The large-scale branch of the plaque estimate is unnecessary on a fixed
contracting ray. Along such a ray the maps have exponentially small
oscillation. Absorption gives a uniform second derivative bound from the
bounds for each fixed iterate. One interpolation then gives the required
decay on tangent vectors.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

section Estimates

variable {X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On the chain used for absorption the iterate number is held fixed.
Thus the initial bound can depend arbitrarily on it. -/
theorem growth_of_fixed_iterates {σ : ℕ × X → ℕ × X} {v : ℕ × X → E → F}
    (hσ : ∀ i, (σ i).1 = i.1) {r : ℕ}
    (hv : ∀ n, ∃ D : ℝ, ∀ x y, y ∈ ball (0 : E) 1 →
      ‖iteratedFDeriv ℝ r (v (n, x)) y‖ ≤ D) :
    DerivativeGrowth σ v r := by
  intro i ε hε
  obtain ⟨D, hD⟩ := hv i.1
  refine ⟨max D 0, fun n y hy ↦ ?_⟩
  have he : (σ^[n] i).1 = i.1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hσ, ih]
  have h : ‖iteratedFDeriv ℝ r (v (σ^[n] i)) y‖ ≤ D := by
    have bound := hD (σ^[n] i).2 y hy
    rw [← he] at bound
    exact bound
  have hexp : 1 ≤ Real.exp (ε * n) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hε.le (Nat.cast_nonneg n))
  exact (h.trans (le_max_left D 0)).trans (le_mul_of_one_le_right (le_max_right D 0) hexp)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The oscillation of a Hölder parametrization on model images decays
exponentially whenever the model operator has Gelfand radius below one. -/
theorem oscillation_of_model {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (hT : gelfandRadius T < 1)
    {v : ℕ × X → E → F} {L θ : ℝ} (hl : 0 ≤ L) (hθ : 0 < θ)
    (h : ∀ n x y, y ∈ closedBall (0 : E) (1 / 2 : ℝ) →
      ‖v (n, x) y - v (n, x) 0‖ ≤ L * ‖T ^ n‖ ^ θ) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ q < 1 ∧ ∀ n x y,
      y ∈ closedBall (0 : E) (1 / 2 : ℝ) →
      ‖v (n, x) y - v (n, x) 0‖ ≤ C * q ^ n := by
  obtain ⟨r, hr, hr'⟩ := exists_between hT
  have hr0 := (gelfandRadius_nonneg T).trans_lt hr
  obtain ⟨B, hb, hb'⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hr
  refine ⟨L * B ^ θ, r ^ θ, by positivity, Real.rpow_pos_of_pos hr0 θ,
    Real.rpow_lt_one hr0.le hr' hθ, fun n x y hy ↦ (h n x y hy).trans ?_⟩
  rw [mul_assoc, Real.rpow_pow_comm hr0.le θ n, ← Real.mul_rpow hb.le (pow_nonneg hr0.le n)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg (T ^ n)) (hb' n) hθ.le) hl

variable {σ : ℕ × X → ℕ × X} {v : ℕ × X → E → F} {b : ℕ × X → F → F}
    {c : ℕ × X → E → E} {M q θ H : ℝ} {L : ℕ → ℝ}

/-- On one fixed ray, the order two bound from absorption and exponential
oscillation suffice to control the derivative at every center. -/
theorem ContractingFamily.derivative_decay (S : ContractingFamily σ v b c M q θ H L)
    (hσ : ∀ i, (σ i).1 = i.1)
    (hv : ∀ r : ℕ, 0 < r → ∀ n, ∃ D : ℝ, ∀ x y, y ∈ ball (0 : E) 1 →
      ‖iteratedFDeriv ℝ r (v (n, x)) y‖ ≤ D)
    {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht' : t < 1)
    (hosc : ∀ n x y, y ∈ closedBall (0 : E) (1 / 2 : ℝ) →
      ‖v (n, x) y - v (n, x) 0‖ ≤ C * t ^ n) :
    ∃ B s : ℝ, 0 ≤ B ∧ 0 < s ∧ s < 1 ∧ ∀ n x,
      ‖fderiv ℝ (v (n, x)) 0‖ ≤ B * s ^ n := by
  have hg : ∀ r, 0 < r → DerivativeGrowth σ v r :=
    fun r hr ↦ growth_of_fixed_iterates (v := v) (r := r) hσ (hv r hr)
  obtain ⟨D, hD⟩ := S.uniform_positive_derivatives hg (1 + 1) (by decide)
  let K := max 0 D
  have hk : 0 ≤ K := le_max_left _ _
  let B := smallModelConstant 1 (1 / 2) C K
  refine ⟨max 0 B, t ^ (1 / 2 : ℝ), le_max_left _ _, by positivity,
    Real.rpow_lt_one ht.le ht' (by norm_num), fun n x ↦ ?_⟩
  have hsub : closedBall (0 : E) (1 / 2 : ℝ) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hh := iteratedFDeriv_small_model_bound (j := 1) (f := v (n, x))
    (R := 1 / 2) (x := 0) (θ := 1) (m := t ^ n) (by decide) (pow_pos ht n)
    (pow_le_one₀ ht.le ht'.le) zero_le_one hC hk (by norm_num) (by norm_num)
    (fun y hy ↦ S.smooth (n, x) y (hsub hy))
    (fun y hy ↦ (hD (n, x) y (hsub hy)).trans (le_max_right _ _))
    (fun y hy ↦ by rw [Real.rpow_one]; exact hosc n x y hy)
  rw [norm_iteratedFDeriv_one] at hh
  rw [Real.rpow_pow_comm ht.le (1 / 2) n]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right 0 B) (by positivity))

end Estimates

variable {X : Type*} {W : X → Type*} [∀ x, NormedAddCommGroup (W x)]
    [∀ x, NormedSpace ℝ (W x)]

/-- Chart data for one summand. The two comparison maps need only have
uniformly bounded norms. This permits an ambient Euclidean target and
a different chart on every plaque. -/
structure RayCharts (f : X → X) (A : ∀ n : ℕ, ∀ x, W x →L[ℝ] W (f^[n] x))
    (P : ∀ x, W x →L[ℝ] W x) (E F V : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- Model operator on the chosen ray. -/
  T : V →L[ℝ] V
  /-- The model sign is negative. -/
  negative : gelfandRadius T < 1
  /-- The iterate in a chart centered at the given point. -/
  chart : ℕ × X → E → F
  /-- Shift along the chain of charts used for absorption. -/
  shift : ℕ × X → ℕ × X
  /-- Shifting the base point preserves the iterate number. -/
  fixed : ∀ i, (shift i).1 = i.1
  /-- The source and target data of the absorption estimate. -/
  family : ∃ b c M q θ H L, ContractingFamily shift chart b c M q θ H L
  /-- Only bounds for fixed iterates are assumed. -/
  regular : ∀ r : ℕ, 0 < r → ∀ n, ∃ D : ℝ, ∀ x y, y ∈ ball (0 : E) 1 →
      ‖iteratedFDeriv ℝ r (chart (n, x)) y‖ ≤ D
  /-- The Hölder estimate expressed in the model norm. -/
  oscillation : ∃ B θ : ℝ, 0 ≤ B ∧ 0 < θ ∧ ∀ n x y, y ∈ closedBall (0 : E) (1 / 2 : ℝ) →
      ‖chart (n, x) y - chart (n, x) 0‖ ≤ B * ‖T ^ n‖ ^ θ
  /-- Differential of the parameter chart and a left inverse for the ambient
  differential, with the projection included in the first map. -/
  compare : ∃ K : ℝ, 0 ≤ K ∧ ∀ n x,
    ∃ (U : W x →L[ℝ] E) (D : F →L[ℝ] W (f^[n] x)), ‖U‖ ≤ K ∧ ‖D‖ ≤ K ∧
      ∀ z, A n x (P x z) = D (fderiv ℝ (chart (n, x)) 0 (U z))

/-- The chart estimates imply uniform exponential decay on the projected tangent vectors. -/
theorem RayCharts.contracts {f : X → X} {A : ∀ n : ℕ, ∀ x, W x →L[ℝ] W (f^[n] x)}
    {P : ∀ x, W x →L[ℝ] W x} {E F V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : RayCharts f A P E F V) : ContractsField f A P := by
  obtain ⟨B, θ, hb, hθ, ho⟩ := R.oscillation
  obtain ⟨C, r, hc, hr, hr', hosc⟩ :=
    oscillation_of_model (v := R.chart) R.T R.negative hb hθ ho
  obtain ⟨_, _, _, _, _, _, _, hs⟩ := R.family
  obtain ⟨D, s, hd, ht, ht', hu⟩ := hs.derivative_decay R.fixed R.regular hc hr hr' hosc
  obtain ⟨K, hk, hcomp⟩ := R.compare
  refine ⟨K * D * K, s, by positivity, ht, ht', fun n x z ↦ ?_⟩
  obtain ⟨U, L, hU, hL, hh⟩ := hcomp n x
  rw [hh]
  have h₁ := U.le_of_opNorm_le hU z
  have h₂ := (fderiv ℝ (R.chart (n, x)) 0).le_of_opNorm_le_of_le (hu n x) h₁
  exact (L.le_of_opNorm_le_of_le hL h₂).trans_eq (by ring)

end SmoothDynamics.RankOne
