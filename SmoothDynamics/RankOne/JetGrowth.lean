/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetLimit
public import SmoothDynamics.RankOne.Wall
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The polynomial radius loss in (2.2)

Choose the return time by bracketing the radius between consecutive powers
of the reciprocal contraction rate. Pulling back the local Hölder estimate
then costs at most a fixed power of the radius. The degree depends only on
the two exponential rates and is independent of the local chart radius.
-/

@[expose] public section

open Filter Function Metric Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

/-- Choose a return time which contracts a prescribed radius and controls
the cost of undoing the linear transformation. -/
theorem polynomial_return_time {a B R s : ℝ} {d : ℕ}
    (ha : 1 < a) (hB : 1 ≤ B) (hR : 1 ≤ R) (hs : 0 ≤ s) (hd : s ≤ a ^ d) :
    ∃ n : ℕ, B * R ≤ a ^ n ∧ s ^ n ≤ (a * B) ^ d * R ^ d := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hB hR) ha
  have ha0 := zero_le_one.trans ha.le
  refine ⟨n + 1, hn'.le, ?_⟩
  calc
    s ^ (n + 1) ≤ (a ^ d) ^ (n + 1) := pow_le_pow_left₀ hs hd _
    _ = (a ^ (n + 1)) ^ d := by rw [← pow_mul, Nat.mul_comm d (n + 1), pow_mul]
    _ ≤ (a * B * R) ^ d := by
      refine pow_le_pow_left₀ (pow_nonneg ha0 _) ?_ d
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hn ha0
    _ = (a * B) ^ d * R ^ d := mul_pow _ _ _

variable {X V : Type*} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : X → X} {T : V ≃L[ℝ] V} {H : X → V}
  {K q C s L θ r : ℝ} {d : ℕ}

/-- A local Hölder bound propagates along the contraction. Any degree
satisfying the rate inequality works, uniformly across return charts. -/
theorem polynomialHolder_of_contraction (hD0 : D 0 = 0) (hH0 : H 0 = 0)
    (he : Semiconj H D T) (hK : 0 ≤ K) (hq : 0 < q) (hq' : q < 1)
    (hD : ∀ n x y, ‖D^[n] x - D^[n] y‖ ≤ K * q ^ n * ‖x - y‖)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hd : s ≤ (q⁻¹) ^ d)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    (hL : 0 ≤ L) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hr : 0 < r)
    (hlocal : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖H x - H y‖ ≤ L * ‖x - y‖ ^ θ) :
    ∃ M : ℝ, PolynomialHolder H M θ d := by
  let B := max 1 (K / r)
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 := zero_le_one.trans hB
  have hKB : K ≤ B * r := (div_le_iff₀ hr).mp (le_max_right _ _)
  have ha : 1 < q⁻¹ := (one_lt_inv₀ hq).mpr hq'
  refine ⟨C * (q⁻¹ * B) ^ d * L * K ^ θ, hH0, by positivity, hθ, hθ', ?_⟩
  intro x y
  let R := 1 + ‖x‖ + ‖y‖
  have hR : 1 ≤ R := by unfold R; linarith [norm_nonneg x, norm_nonneg y]
  have hR0 := zero_le_one.trans hR
  obtain ⟨n, hn, hcost⟩ := polynomial_return_time ha hB hR hs hd
  have hentry (z : X) (hz : ‖z‖ ≤ R) : ‖D^[n] z‖ ≤ r := by
    have h := hD n z 0
    rw [iterate_fixed hD0, sub_zero, sub_zero] at h
    refine h.trans ?_
    calc
      K * q ^ n * ‖z‖ ≤ B * r * q ^ n * R :=
        mul_le_mul (mul_le_mul_of_nonneg_right hKB (pow_nonneg hq.le n)) hz
          (norm_nonneg z) (by positivity)
      _ = r * (q ^ n * (B * R)) := by ring
      _ ≤ r * (q ^ n * (q⁻¹) ^ n) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hn (pow_nonneg hq.le n)) hr.le
      _ = r := by rw [← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]
  have hx := hentry x (by unfold R; linarith [norm_nonneg y])
  have hy := hentry y (by unfold R; linarith [norm_nonneg x])
  have hxy : ‖D^[n] x - D^[n] y‖ ≤ K * ‖x - y‖ :=
    (hD n x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hK (pow_le_one₀ hq.le hq'.le)) (norm_nonneg _))
  have hsmall := (hlocal _ _ hx hy).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hxy hθ.le) hL)
  rw [Real.mul_rpow hK (norm_nonneg _)] at hsmall
  have hsub : Semiconj₂ T (· - ·) (· - ·) := fun v w => map_sub T v w
  have hleft : LeftInverse T.symm T := T.symm_apply_apply
  have hundo : (T.symm : V → V)^[n] (H (D^[n] x) - H (D^[n] y)) = H x - H y := by
    have hs : (T : V → V)^[n] (H x - H y) =
        (T : V → V)^[n] (H x) - (T : V → V)^[n] (H y) := hsub.iterate n _ _
    rw [he.iterate_right n x, he.iterate_right n y, ← hs]
    exact hleft.iterate n _
  have hback := hinv n (H (D^[n] x) - H (D^[n] y))
  rw [hundo] at hback
  refine hback.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hcost hC) hsmall
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold R
  ring

/-- Equation (2.2) for a jet map composed with a locally Hölder conjugacy.
The degree is specified only through the contraction and inverse growth rates. -/
theorem IsJetLimit.polynomialHolder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {u J : E → V} (hJ : IsJetLimit f T u J) (hsm : ContDiff ℝ ∞ J)
    (hJ0 : J 0 = 0) (h : X ≃ₜ E) (h0 : h 0 = 0) (he : Semiconj h D f)
    (hD0 : D 0 = 0) (hK : 0 ≤ K) (hq : 0 < q) (hq' : q < 1)
    (hD : ∀ n x y, ‖D^[n] x - D^[n] y‖ ≤ K * q ^ n * ‖x - y‖)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hd : s ≤ (q⁻¹) ^ d)
    (hinv : ∀ n v, ‖(T.symm : V → V)^[n] v‖ ≤ C * s ^ n * ‖v‖)
    (hL : 0 ≤ L) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hr : 0 < r)
    (hlocal : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖h x - h y‖ ≤ L * ‖x - y‖ ^ θ) :
    ∃ M : ℝ, PolynomialHolder (J ∘ h) M θ d := by
  let B := ‖fderiv ℝ J 0‖ + 1
  have hB : 0 ≤ B := by unfold B; positivity
  have hb : ‖fderiv ℝ J 0‖ < B := lt_add_one _
  have hnear : {z : E | ‖fderiv ℝ J z‖ < B} ∈ 𝓝 (0 : E) :=
    ((hsm.continuous_fderiv (by simp)).norm.tendsto 0).eventually (gt_mem_nhds hb)
  obtain ⟨δ, hδ, hδ'⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  have hder (z : E) (hz : z ∈ closedBall 0 δ) : ‖fderiv ℝ J z‖ ≤ B := by
    have hz' : ‖fderiv ℝ J z‖ < B := hδ' hz
    exact hz'.le
  have hpre : h ⁻¹' closedBall 0 δ ∈ 𝓝 (0 : X) :=
    h.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact closedBall_mem_nhds _ hδ)
  obtain ⟨ρ, hρ, hρ'⟩ := nhds_basis_closedBall.mem_iff.mp hpre
  have hin (x : X) (hx : ‖x‖ ≤ min r ρ) : h x ∈ closedBall 0 δ := by
    have hx' : x ∈ closedBall 0 ρ := by
      rw [mem_closedBall, dist_zero_right]
      exact hx.trans (min_le_right _ _)
    exact hρ' hx'
  have hsem : Semiconj (J ∘ h) D T :=
    fun x => (congrArg J (he x)).trans (hJ.semiconj (h x))
  have hz : (J ∘ h) 0 = 0 := by rw [comp_apply, h0, hJ0]
  refine polynomialHolder_of_contraction hD0 hz hsem hK hq hq' hD hC hs hd hinv
    (mul_nonneg hB hL) hθ hθ' (lt_min hr hρ) ?_
  intro x y hx hy
  have hl := (convex_closedBall (0 : E) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hsm.differentiable (by simp) z) hder
    (hin y hy) (hin x hx)
  rw [mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left
    (hlocal x y (hx.trans (min_le_left _ _)) (hy.trans (min_le_left _ _))) hB)

end SmoothDynamics.RankOne
