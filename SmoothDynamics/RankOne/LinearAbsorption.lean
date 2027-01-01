/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.HigherAbsorption
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The linear target case of the absorption lemma

For `vᵢ = Bᵢ ∘ v_{σ i} ∘ cᵢ + eᵢ`, linearity of `Bᵢ` leaves only one
differentiated factor of `v_{σ i}` in every term. The lower terms therefore
have exponents at most `(r - 1) / r`. A bound on values suffices in place of
positive Hölder regularity.
-/

@[expose] public section

open Metric Set
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

variable {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Precomposition by a smooth contraction under the interpolation bounds
corresponding to bounded increments. -/
theorem linear_source_bound {r : ℕ} {U a q : ℝ} {v : E → F} {c : E → E} {x : E}
    (hr : 0 < r) (hU : 1 ≤ U) (ha : 0 ≤ a)
    (hc : ContDiffAt ℝ ∞ c x) (hv : ContDiffAt ℝ ∞ v (c x))
    (hq : ‖iteratedFDeriv ℝ 1 c x‖ ≤ q)
    (hcnd : ∀ j, 0 < j → j ≤ r → ‖iteratedFDeriv ℝ j c x‖ ≤ U)
    (htop : ‖iteratedFDeriv ℝ r v (c x)‖ ≤ a)
    (hinter : ∀ j, 0 < j → j ≤ r →
      ‖iteratedFDeriv ℝ j v (c x)‖ ≤ U * (1 + a) ^ ((j : ℝ) / r)) :
    ‖iteratedFDeriv ℝ r (v ∘ c) x‖ ≤
      a * q ^ r + innerCost r U r * (1 + a) ^ (((r : ℝ) - 1) / r) := by
  let W := (1 + a) ^ (((r : ℝ) - 1) / r)
  have hU₀ := zero_le_one.trans hU
  have hW : 0 ≤ W := Real.rpow_nonneg (by positivity) _
  have hlow : ∀ j, 0 < j → j < r → ‖iteratedFDeriv ℝ j v (c x)‖ ≤ U * W := by
    intro j hj hjr
    have hgap : (j : ℝ) + 1 ≤ r := by exact_mod_cast (show j + 1 ≤ r from hjr)
    exact (hinter j hj hjr.le).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right ha)
        (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hgap) (Nat.cast_nonneg r))) hU₀)
  refine (source_composition_bound (fun _ => U * W) hr hU ha hc hv hq hcnd
    (htop.trans (le_add_of_nonneg_right (mul_nonneg hU₀ hW))) hlow
    (mul_nonneg hU₀ hW)).trans ?_
  unfold innerCost
  rw [Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  exact fun _ _ => le_of_eq (mul_right_comm U W (U ^ r))

/-- A family with bounded values, linear maps on the target, and smooth
inhomogeneous errors. -/
structure LinearTargetFamily (σ : I → I) (v : I → E → F) (B : I → F →L[ℝ] F)
    (c : I → E → E) (e : I → E → F) (M q H : ℝ) (L : ℕ → ℝ) : Prop where
  /-- The contraction estimate is positive. -/
  q_pos : 0 < q
  /-- The source derivative bound is strictly below one. -/
  q_lt_one : q < 1
  /-- Nonnegative bound on the target maps. -/
  target_nonneg : 0 ≤ M
  /-- Nonnegative bound on the values. -/
  values_nonneg : 0 ≤ H
  /-- Uniform bound on values, with no Hölder assumption. -/
  values : ∀ i, ∀ x ∈ ball 0 1, ‖v i x‖ ≤ H
  /-- Smoothness of the maps to be bounded. -/
  smooth : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (v i) x
  /-- Smoothness of the contractions. -/
  source_smooth : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (c i) x
  /-- Smoothness of the errors. -/
  error_smooth : ∀ i, ∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ (e i) x
  /-- Each contraction fixes zero. -/
  fixes : ∀ i, c i 0 = 0
  /-- Uniform norm bound for the target operators. -/
  target : ∀ i, ‖B i‖ ≤ M
  /-- First derivative estimate for the source contractions. -/
  source_first : ∀ i, ∀ x ∈ ball 0 1, ‖fderiv ℝ (c i) x‖ ≤ q
  /-- Uniform bounds on positive orders of the source maps. -/
  source_bounds : ∀ i, ∀ x ∈ ball 0 1, ∀ r j, 0 < j → j ≤ r →
    ‖iteratedFDeriv ℝ j (c i) x‖ ≤ L r
  /-- Uniform bounds on positive orders of the errors. -/
  error_bounds : ∀ i, ∀ x ∈ ball 0 1, ∀ r j, 0 < j → j ≤ r →
    ‖iteratedFDeriv ℝ j (e i) x‖ ≤ L r
  /-- The equation relating consecutive charts. -/
  equation : ∀ i, EqOn (v i) ((B i ∘ v (σ i) ∘ c i) + e i) (ball 0 1)

/-- The explicit uniform bound at the order where the principal term
contracts. -/
noncomputable def linearOrderBound (r : ℕ) (M q H L : ℝ) : ℝ :=
  let U := chartCoefficient r q (2 * H) L
  2 * absorptionOffset (M * innerCost r U r + U) (((r : ℝ) - 1) / r)

namespace LinearTargetFamily

variable {σ : I → I} {v : I → E → F} {B : I → F →L[ℝ] F} {c : I → E → E}
  {e : I → E → F} {M q H : ℝ} {L : ℕ → ℝ} {r : ℕ}
  (S : LinearTargetFamily σ v B c e M q H L)
include S

theorem margin (i : I) {x : E} (hx : x ∈ ball 0 1) :
    closedBall (c i x) (1 - q) ⊆ ball 0 1 :=
  contraction_margin S.q_pos (S.fixes i) (S.source_smooth i) (S.source_first i) hx

theorem mapsTo (i : I) : MapsTo (c i) (ball 0 1) (ball 0 1) :=
  fun _ hx => S.margin i hx (mem_closedBall_self (sub_nonneg.mpr S.q_lt_one.le))

theorem derivative_step (i : I) {x : E} (hx : x ∈ ball 0 1) {j : ℕ} (hj : 0 < j)
    (hjr : j ≤ r) : ‖iteratedFDeriv ℝ j (v i) x‖ ≤
      M * ‖iteratedFDeriv ℝ j (v (σ i) ∘ c i) x‖ + L r := by
  have heq : v i =ᶠ[𝓝 x] (B i ∘ v (σ i) ∘ c i) + e i := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact S.equation i hy
  have hv := (S.smooth (σ i) _ (S.mapsTo i hx)).comp x (S.source_smooth i x hx)
  have hB : ContDiffAt ℝ ∞ (B i ∘ v (σ i) ∘ c i) x := (B i).contDiff.contDiffAt.comp x hv
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_add_apply (i := j)
    (hB.of_le (by simp)) ((S.error_smooth i x hx).of_le (by simp))]
  refine (norm_add_le _ _).trans (add_le_add ?_ (S.error_bounds i x hx r j hj hjr))
  exact ((B i).norm_iteratedFDeriv_comp_left (n := j) hv (by simp)).trans
    (mul_le_mul_of_nonneg_right (S.target i) (norm_nonneg _))

theorem interpolate (i : I) {x : E} (hx : x ∈ ball 0 1) {a : ℝ} (ha : 0 ≤ a)
    (htop : ∀ y ∈ ball 0 1, ‖iteratedFDeriv ℝ r (v (σ i)) y‖ ≤ a)
    (j : ℕ) (hj : 0 < j) (hjr : j ≤ r) :
    ‖iteratedFDeriv ℝ j (v (σ i)) (c i x)‖ ≤
      chartCoefficient r q (2 * H) (L r) * (1 + a) ^ ((j : ℝ) / r) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hj.trans_le hjr
  have hm := S.margin i hx
  have hosc : ∀ y ∈ closedBall (c i x) (1 - q), ∀ z ∈ closedBall (c i x) (1 - q),
      ‖v (σ i) z - v (σ i) y‖ ≤ 2 * H * ‖z - y‖ ^ (0 : ℝ) := by
    intro y hy z hz
    rw [Real.rpow_zero, mul_one, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (S.values _ _ (hm hz)) (S.values _ _ (hm hy)))
  have hi := iteratedFDeriv_holder_interpolation hj hjr le_rfl hr (sub_pos.mpr S.q_lt_one)
    (sub_le_self _ S.q_pos.le) (mul_nonneg zero_le_two S.values_nonneg) ha
    (fun y hy => S.smooth _ y (hm hy)) (fun y hy => htop y (hm hy)) hosc
  rw [sub_zero, sub_zero] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (Real.rpow_nonneg (by positivity) _))

/-- The high-order estimate for a linear target and additive errors.
No positive Hölder exponent occurs in the hypotheses. -/
theorem high_order_bound (hr : 0 < r) (hsmall : M * q ^ r ≤ 1 / 4)
    (a : I → ℝ)
    (hsup : ∀ i, IsLUB ((fun x => ‖iteratedFDeriv ℝ r (v i) x‖) '' ball 0 1) (a i))
    (i : I) (hg : SubexponentialChain σ a i ∨ ∃ p : ℕ, 0 < p ∧ σ^[p] i = i) :
    a i ≤ linearOrderBound r M q H (L r) := by
  let U := chartCoefficient r q (2 * H) (L r)
  let η := ((r : ℝ) - 1) / r
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ := zero_le_one.trans hU
  have hL : L r ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hC := add_nonneg (mul_nonneg S.target_nonneg (innerCost_nonneg r r hU₀)) hU₀
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have hη₀ : 0 ≤ η := div_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg _)
  have hη : η < 1 := (div_lt_one (zero_lt_one.trans_le hr')).mpr (sub_lt_self _ zero_lt_one)
  have hub : ∀ k, ∀ x ∈ ball 0 1, ‖iteratedFDeriv ℝ r (v k) x‖ ≤ a k :=
    fun k x hx => (hsup k).1 ⟨x, hx, rfl⟩
  have ha : ∀ k, 0 ≤ a k := fun k =>
    (norm_nonneg (iteratedFDeriv ℝ r (v k) 0)).trans (hub k 0 (mem_ball_self zero_lt_one))
  have hstep : ∀ k, a k ≤ a (σ k) / 4 + (M * innerCost r U r + U) * (1 + a (σ k)) ^ η := by
    intro k
    apply (hsup k).2
    rintro _ ⟨x, hx, rfl⟩
    have hm := S.mapsTo k hx
    have hq : ‖iteratedFDeriv ℝ 1 (c k) x‖ ≤ q := by
      rw [norm_iteratedFDeriv_one]
      exact S.source_first k x hx
    have hsrc := linear_source_bound hr hU (ha (σ k)) (S.source_smooth k x hx)
      (S.smooth (σ k) _ hm) hq (fun j hj hjr => (S.source_bounds k x hx r j hj hjr).trans hL)
      (hub _ _ hm) (S.interpolate k hx (ha (σ k)) (hub (σ k)))
    refine (S.derivative_step k hx hr le_rfl).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hsrc S.target_nonneg) hL).trans ?_)
    have hpow := Real.one_le_rpow (le_add_of_nonneg_right (ha (σ k))) hη₀
    linarith only [mul_le_mul_of_nonneg_right hsmall (ha (σ k)),
      mul_le_mul_of_nonneg_left hpow hU₀]
  rcases hg with hg | ⟨p, hp, hret⟩
  · exact subexponential_absorption hC hη ha hstep hg
  · exact periodic_absorption hC hη ha hstep hp hret

/-- Bounded values and subexponential growth imply uniform bounds at
all positive orders in the linear target case of Lemma 2.1. -/
theorem uniform_positive_derivatives (hg : ∀ r, 0 < r → DerivativeGrowth σ v r)
    (j : ℕ) (hj : 0 < j) :
    ∃ D : ℝ, ∀ i, ∀ x ∈ ball 0 1, ‖iteratedFDeriv ℝ j (v i) x‖ ≤ D := by
  obtain ⟨r, hjr, hsmall⟩ := exists_absorption_order M S.q_pos.le S.q_lt_one j
  have hr := hj.trans_le hjr
  have hg' := hg r hr
  let U := chartCoefficient r q (2 * H) (L r)
  let D := linearOrderBound r M q H (L r)
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ := zero_le_one.trans hU
  have hD : 0 ≤ D := mul_nonneg zero_le_two (absorptionOffset_nonneg
    (add_nonneg (mul_nonneg S.target_nonneg (innerCost_nonneg r r hU₀)) hU₀) _)
  refine ⟨M * compositionEstimate (fun _ => U * (1 + D)) (fun _ => L r) j + L r, ?_⟩
  intro i x hx
  have htop : ∀ y ∈ ball 0 1, ‖iteratedFDeriv ℝ r (v (σ i)) y‖ ≤ D := by
    intro y hy
    exact ((hg'.isLUB (σ i)).1 ⟨y, hy, rfl⟩).trans
      (S.high_order_bound hr hsmall (fun k => derivativeSize r (v k)) hg'.isLUB
        (σ i) (Or.inl (hg'.chain _)))
  refine (S.derivative_step i hx hj hjr).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ S.target_nonneg) le_rfl)
  refine composition_estimate hj (S.source_smooth i x hx) (S.smooth _ _ (S.mapsTo i hx))
    ?_ (fun k hk hkj => S.source_bounds i x hx r k hk (hkj.trans hjr))
  intro k hk hkj
  have hkr := hkj.trans hjr
  have hkr' : (k : ℝ) ≤ r := by exact_mod_cast hkr
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  exact (S.interpolate i hx hD htop k hk hkr).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right hD) ((div_le_one hr').mpr hkr')) hU₀)

end LinearTargetFamily

end SmoothDynamics.RankOne
