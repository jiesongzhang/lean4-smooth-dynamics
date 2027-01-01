/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Composition
public import SmoothDynamics.RankOne.HigherInterpolation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform derivative bounds independent of the period

The nonlinear part of Lemma 2.1 is proved here for maps between real normed
spaces, on the open unit ball. The hypotheses concern derivatives of the
given maps, the Hölder constant, and the growth along a chain. There is no
assumed recurrence for the derivative norms.

A contraction sends the entire ball into a region with a uniform margin.
We use finite differences there and the composition equation on the whole
ball. At a sufficiently high order the coefficient of the highest derivative
is at most one quarter. The growth hypothesis then eliminates the dependence
on the starting index. A second application of the chain rule bounds the
lower derivatives up to the boundary of the open ball.
-/

@[expose] public section

open Metric Set Filter
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

variable {I E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The chain of charts in the nonlinear part of Lemma 2.1. The number
`L r` bounds all derivatives of the given outer and source maps through
order `r`. Data on the target are needed only along the composition. -/
structure ContractingFamily (σ : I → I) (v : I → E → F) (b : I → F → F)
    (c : I → E → E) (M q θ H : ℝ) (L : ℕ → ℝ) : Prop where
  /-- The source derivative bound is positive. -/
  q_pos : 0 < q
  /-- The source derivative bound is strictly contracting. -/
  q_lt_one : q < 1
  /-- Positive Hölder regularity absorbs the nonlinear products. -/
  exponent_pos : 0 < θ
  /-- The Hölder exponent is below one. -/
  exponent_lt_one : θ < 1
  /-- The common Hölder constant is nonnegative. -/
  constant_nonneg : 0 ≤ H
  /-- Smoothness of the maps to be estimated. -/
  smooth : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (v i) x
  /-- Smoothness of the contractions. -/
  source_smooth : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (c i) x
  /-- Smoothness of the outer maps at the points used. -/
  target_smooth : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (b i) (v (σ i) (c i x))
  /-- Each contraction fixes the center. -/
  fixes : ∀ i, c i 0 = 0
  /-- The sharp first derivative estimate on the source. -/
  source_first : ∀ i, ∀ x ∈ ball 0 1, ‖fderiv ℝ (c i) x‖ ≤ q
  /-- The sharp first derivative estimate on the target. -/
  target_first : ∀ i, ∀ x ∈ ball 0 1, ‖fderiv ℝ (b i) (v (σ i) (c i x))‖ ≤ M
  /-- Uniform bounds for all positive orders of the source maps. -/
  source_bounds : ∀ i, ∀ x ∈ ball 0 1, ∀ r j, 0 < j → j ≤ r →
    ‖iteratedFDeriv ℝ j (c i) x‖ ≤ L r
  /-- Uniform bounds for all positive orders of the outer maps. -/
  target_bounds : ∀ i, ∀ x ∈ ball 0 1, ∀ r j, 0 < j → j ≤ r →
    ‖iteratedFDeriv ℝ j (b i) (v (σ i) (c i x))‖ ≤ L r
  /-- A uniform bound for increments. -/
  holder : ∀ i, ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1, ‖v i y - v i x‖ ≤ H * ‖y - x‖ ^ θ
  /-- The actual equation between consecutive charts. -/
  equation : ∀ i, EqOn (v i) (b i ∘ v (σ i) ∘ c i) (ball 0 1)

/-- The order-`r` supremum of the derivative on a unit ball, when bounded. -/
noncomputable def derivativeSize (r : ℕ) (f : E → F) : ℝ :=
  sSup ((fun x => ‖iteratedFDeriv ℝ r f x‖) '' ball 0 1)

/-- Pointwise form of the chain growth hypothesis at one order. -/
def DerivativeGrowth (σ : I → I) (v : I → E → F) (r : ℕ) : Prop :=
  ∀ i, ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ n : ℕ, ∀ x ∈ ball 0 1,
    ‖iteratedFDeriv ℝ r (v (σ^[n] i)) x‖ ≤ A * Real.exp (ε * n)

variable {σ : I → I} {v : I → E → F} {b : I → F → F} {c : I → E → E}
  {M q θ H : ℝ} {L : ℕ → ℝ} {r : ℕ}

theorem DerivativeGrowth.isLUB (hg : DerivativeGrowth σ v r) (i : I) :
    IsLUB ((fun x => ‖iteratedFDeriv ℝ r (v i) x‖) '' ball 0 1) (derivativeSize r (v i)) := by
  obtain ⟨A, hA⟩ := hg i 1 zero_lt_one
  refine isLUB_csSup ⟨_, 0, mem_ball_self zero_lt_one, rfl⟩ ⟨A, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa using hA 0 x hx

theorem DerivativeGrowth.chain (hg : DerivativeGrowth σ v r) (i : I) :
    SubexponentialChain σ (fun j => derivativeSize r (v j)) i := by
  intro ε hε
  obtain ⟨A, hA⟩ := hg i ε hε
  refine ⟨A, fun n => (hg.isLUB (σ^[n] i)).2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hA n x hx

/-- The common bound used for derivatives of the outer maps and for the
coefficients of the interpolation estimates. -/
noncomputable def chartCoefficient (r : ℕ) (q H L : ℝ) : ℝ :=
  max 1 (max L (interpolationConstant r H (1 - q)))

/-- Uniform bound at a high order. It has no dependence on a growth prefactor. -/
noncomputable def higherOrderBound (r : ℕ) (q θ H L : ℝ) : ℝ :=
  2 * absorptionOffset (compositionCost r (chartCoefficient r q H L))
    (((r : ℝ) - 2 * θ) / (r - θ))

/-- A contraction provides the margin needed for interior interpolation. -/
theorem contraction_margin {f : E → E} {x : E} (hq : 0 < q) (hfix : f 0 = 0)
    (hf : ∀ y ∈ ball 0 1, ContDiffAt ℝ ∞ f y)
    (hfirst : ∀ y ∈ ball 0 1, ‖fderiv ℝ f y‖ ≤ q) (hx : x ∈ ball 0 1) :
    closedBall (f x) (1 - q) ⊆ ball 0 1 := by
  have hdiff : ∀ y ∈ ball 0 1, DifferentiableAt ℝ f y :=
    fun y hy => (hf y hy).differentiableAt (by simp)
  have h := (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le hdiff
    hfirst (mem_ball_self zero_lt_one) hx
  rw [hfix, sub_zero, sub_zero] at h
  rw [mem_ball, dist_zero_right] at hx
  have hsmall : dist (f x) 0 < q := by
    rw [dist_zero_right]
    exact h.trans_lt (mul_lt_of_lt_one_right hq hx)
  intro y hy
  rw [mem_closedBall] at hy
  rw [mem_ball]
  linarith only [dist_triangle y (f x) 0, hy, hsmall]

/-- Every requested order is dominated by an order at which the principal
coefficient is small. -/
theorem exists_absorption_order (M : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1) (j : ℕ) :
    ∃ r : ℕ, j ≤ r ∧ M * q ^ r ≤ 1 / 4 := by
  have ht : Tendsto (fun n : ℕ => M * q ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).const_mul M
  obtain ⟨r, hjr, hr⟩ := ((eventually_ge_atTop j).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  exact ⟨r, hjr, hr.le⟩

namespace ContractingFamily

variable (S : ContractingFamily σ v b c M q θ H L)
include S

/-- The same radius works at every point of every image chart. -/
theorem margin (i : I) {x : E} (hx : x ∈ ball 0 1) :
    closedBall (c i x) (1 - q) ⊆ ball 0 1 :=
  contraction_margin S.q_pos (S.fixes i) (S.source_smooth i) (S.source_first i) hx

theorem mapsTo (i : I) : MapsTo (c i) (ball 0 1) (ball 0 1) :=
  fun _ hx => S.margin i hx (mem_closedBall_self (sub_nonneg.mpr S.q_lt_one.le))

theorem derivative_equation (i : I) {x : E} (hx : x ∈ ball 0 1) (j : ℕ) :
    iteratedFDeriv ℝ j (v i) x = iteratedFDeriv ℝ j (b i ∘ v (σ i) ∘ c i) x := by
  have heq : v i =ᶠ[𝓝 x] b i ∘ v (σ i) ∘ c i := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact S.equation i hy
  exact (heq.iteratedFDeriv ℝ j).eq_of_nhds

theorem interpolate (i : I) {x : E} (hx : x ∈ ball 0 1) {a : ℝ} (ha : 0 ≤ a)
    (htop : ∀ y ∈ ball 0 1, ‖iteratedFDeriv ℝ r (v (σ i)) y‖ ≤ a)
    (j : ℕ) (hj : 0 < j) (hjr : j ≤ r) :
    ‖iteratedFDeriv ℝ j (v (σ i)) (c i x)‖ ≤
      chartCoefficient r q H (L r) * (1 + a) ^ (((j : ℝ) - θ) / (r - θ)) := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hj.trans_le hjr)
  have hm := S.margin i hx
  refine (iteratedFDeriv_holder_interpolation hj hjr S.exponent_pos.le
    (S.exponent_lt_one.trans_le hr) (sub_pos.mpr S.q_lt_one) (sub_le_self _ S.q_pos.le)
    S.constant_nonneg ha (fun y hy => S.smooth _ y (hm hy)) (fun y hy => htop y (hm hy))
    (fun y hy z hz => S.holder _ y (hm hy) z (hm hz))).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (Real.rpow_nonneg (by positivity) _)

/-- Absorption at an arbitrary order with small principal coefficient.
The same bound applies to a periodic chain and to a subexponential chain. -/
theorem high_order_bound (hr : 0 < r) (hsmall : M * q ^ r ≤ 1 / 4)
    (a : I → ℝ)
    (hsup : ∀ i, IsLUB ((fun x => ‖iteratedFDeriv ℝ r (v i) x‖) '' ball 0 1) (a i))
    (i : I) (hg : SubexponentialChain σ a i ∨ ∃ p : ℕ, 0 < p ∧ σ^[p] i = i) :
    a i ≤ higherOrderBound r q θ H (L r) := by
  let U := chartCoefficient r q H (L r)
  let η := ((r : ℝ) - 2 * θ) / (r - θ)
  have hU : 1 ≤ U := le_max_left _ _
  have hL : L r ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hC := compositionCost_nonneg r (zero_le_one.trans hU)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have hη : η < 1 := by
    apply (div_lt_one (sub_pos.mpr (S.exponent_lt_one.trans_le hr'))).mpr
    linarith only [S.exponent_pos]
  have hub : ∀ k, ∀ x ∈ ball 0 1, ‖iteratedFDeriv ℝ r (v k) x‖ ≤ a k :=
    fun k x hx => (hsup k).1 ⟨x, hx, rfl⟩
  have ha : ∀ k, 0 ≤ a k := fun k =>
    (norm_nonneg (iteratedFDeriv ℝ r (v k) 0)).trans (hub k 0 (mem_ball_self zero_lt_one))
  have hstep : ∀ k, a k ≤ a (σ k) / 4 + compositionCost r U * (1 + a (σ k)) ^ η := by
    intro k
    apply (hsup k).2
    rintro _ ⟨x, hx, rfl⟩
    change ‖iteratedFDeriv ℝ r (v k) x‖ ≤ _
    rw [S.derivative_equation k hx]
    have hm := S.mapsTo k hx
    have hfirst : ‖iteratedFDeriv ℝ 1 (b k) (v (σ k) (c k x))‖ ≤ M := by
      rw [norm_iteratedFDeriv_one]
      exact S.target_first k x hx
    have hq : ‖iteratedFDeriv ℝ 1 (c k) x‖ ≤ q := by
      rw [norm_iteratedFDeriv_one]
      exact S.source_first k x hx
    refine (triple_composition_bound hr S.exponent_pos.le S.exponent_lt_one hU (ha (σ k))
      (S.source_smooth k x hx) (S.smooth _ _ hm) (S.target_smooth k x hx)
      hfirst hq (hub _ _ hm) (fun j hj hjr => (S.target_bounds k x hx r j hj hjr).trans hL)
      (fun j hj hjr => (S.source_bounds k x hx r j hj hjr).trans hL)
      (S.interpolate k hx (ha (σ k)) (hub (σ k)))).trans (add_le_add ?_ le_rfl)
    linarith only [mul_le_mul_of_nonneg_right hsmall (ha (σ k))]
  rcases hg with hg | ⟨p, hp, hret⟩
  · exact subexponential_absorption hC hη ha hstep hg
  · exact periodic_absorption hC hη ha hstep hp hret

end ContractingFamily

/-- A bound for the derivative of order `j` of a composition if the two
sequences of derivative bounds are `A` and `B`. -/
noncomputable def compositionEstimate (A B : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ p : OrderedFinpartition j, A p.length * ∏ i, B (p.partSize i)

theorem composition_estimate {A B : ℕ → ℝ} {j : ℕ} {f : E → F} {g : F → G} {x : E}
    (hj : 0 < j) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (hA : ∀ k, 0 < k → k ≤ j → ‖iteratedFDeriv ℝ k g (f x)‖ ≤ A k)
    (hB : ∀ k, 0 < k → k ≤ j → ‖iteratedFDeriv ℝ k f x‖ ≤ B k) :
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ compositionEstimate A B j := by
  unfold compositionEstimate
  refine (chain_rule_norm_sum j hg hf).trans (Finset.sum_le_sum ?_)
  intro p _
  have h := hA p.length (p.length_pos hj) p.length_le
  refine mul_le_mul h (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    ((norm_nonneg (iteratedFDeriv ℝ p.length g (f x))).trans h)
  exact fun i _ => hB _ (p.partSize_pos i) (p.partSize_le i)

/-- The bound for a lower derivative after returning from the interior to
the full chart via the composition equation. -/
noncomputable def lowerOrderBound (j r : ℕ) (q θ H L : ℝ) : ℝ :=
  let V := chartCoefficient r q H L * (1 + higherOrderBound r q θ H L)
  compositionEstimate (compositionEstimate (fun _ => L) (fun _ => V)) (fun _ => L) j

namespace ContractingFamily

variable (S : ContractingFamily σ v b c M q θ H L)
include S

/-- A bound at any order through `r` on the entire open unit ball.
The constant is selected independently of the index set and chains. -/
theorem derivative_bound {j : ℕ} (hj : 0 < j) (hjr : j ≤ r)
    (hsmall : M * q ^ r ≤ 1 / 4) (hg : DerivativeGrowth σ v r)
    (i : I) (x : E) (hx : x ∈ ball 0 1) :
    ‖iteratedFDeriv ℝ j (v i) x‖ ≤ lowerOrderBound j r q θ H (L r) := by
  let B := higherOrderBound r q θ H (L r)
  let U := chartCoefficient r q H (L r)
  have hU : 1 ≤ U := le_max_left _ _
  have hB : 0 ≤ B := mul_nonneg zero_le_two
    (absorptionOffset_nonneg (compositionCost_nonneg r (zero_le_one.trans hU)) _)
  have htop : ∀ y ∈ ball 0 1, ‖iteratedFDeriv ℝ r (v (σ i)) y‖ ≤ B := by
    intro y hy
    exact ((hg.isLUB (σ i)).1 ⟨y, hy, rfl⟩).trans
      (S.high_order_bound (hj.trans_le hjr) hsmall
        (fun k => derivativeSize r (v k)) hg.isLUB (σ i) (Or.inl (hg.chain _)))
  have hmid : ∀ k, 0 < k → k ≤ r → ‖iteratedFDeriv ℝ k (v (σ i)) (c i x)‖ ≤ U * (1 + B) := by
    intro k hk hkr
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hk.trans_le hkr)
    have hkr' : (k : ℝ) ≤ r := by exact_mod_cast hkr
    refine (S.interpolate i hx hB htop k hk hkr).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right hB) ?_)
        (zero_le_one.trans hU))
    exact (div_le_one (sub_pos.mpr (S.exponent_lt_one.trans_le hr'))).mpr
      (sub_le_sub hkr' le_rfl)
  have hv := S.smooth (σ i) _ (S.mapsTo i hx)
  have hb := S.target_smooth i x hx
  rw [S.derivative_equation i hx]
  refine composition_estimate (f := c i) (g := b i ∘ v (σ i))
    (A := compositionEstimate (fun _ => L r) (fun _ => U * (1 + B)))
    (B := fun _ => L r) hj (S.source_smooth i x hx) (hb.comp _ hv) ?_
    (fun k hk hkj => S.source_bounds i x hx r k hk (hkj.trans hjr))
  exact fun k hk hkj => composition_estimate (f := v (σ i)) (g := b i) hk hv hb
    (fun t ht htk => S.target_bounds i x hx r t ht (htk.trans (hkj.trans hjr)))
    (fun t ht htk => hmid _ ht (htk.trans (hkj.trans hjr)))

/-- Uniform bounds at every positive order under the pointwise chain
hypothesis. The common Hölder exponent may be arbitrarily small. -/
theorem uniform_positive_derivatives (hg : ∀ r, 0 < r → DerivativeGrowth σ v r)
    (j : ℕ) (hj : 0 < j) :
    ∃ B : ℝ, ∀ i, ∀ x ∈ ball 0 1, ‖iteratedFDeriv ℝ j (v i) x‖ ≤ B := by
  obtain ⟨r, hjr, hr⟩ := exists_absorption_order M S.q_pos.le S.q_lt_one j
  exact ⟨_, S.derivative_bound hj hjr hr (hg r (hj.trans_le hjr))⟩

end ContractingFamily

end SmoothDynamics.RankOne
