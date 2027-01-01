/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Absorption
public import SmoothDynamics.RankOne.Interpolation
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A second-order absorption theorem on the open unit ball

Consider a family of twice differentiable functions with a common Hölder
bound. We assume a composition equation with a contracting source map and
uniform derivative estimates on the two outer maps. Once the coefficient of
the highest derivative is at most one quarter, the derivatives of orders one
and two have uniform bounds. Interpolation takes place only on the image of
the contraction, where a fixed interior margin is available.

This is the order-two case of Lemma 2.1 for maps to a real normed space.
The theorem includes both periodic chains and subexponentially growing chains.
-/

@[expose] public section

open Metric Set
open scoped Topology

namespace SmoothDynamics.RankOne

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A differentiable map with derivative bounded by `P` and Lipschitz with
constant `Q` on the specified set. -/
structure DerivativeBoundsOn (f : E → F) (s : Set E) (P Q : ℝ) : Prop where
  /-- Nonnegative derivative bound. -/
  first_nonneg : 0 ≤ P
  /-- Nonnegative bound on variation of the derivative. -/
  second_nonneg : 0 ≤ Q
  /-- Ambient differentiability at each point of the set. -/
  diff : ∀ x ∈ s, DifferentiableAt ℝ f x
  /-- The derivative is uniformly bounded. -/
  first : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ P
  /-- The derivative satisfies a Lipschitz estimate on the set. -/
  variation : ∀ x ∈ s, ∀ y ∈ s, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ Q * ‖y - x‖

namespace DerivativeBoundsOn

variable {f : E → F} {g : F → G} {s : Set E} {t : Set F} {P Q M N : ℝ}

/-- A bound on the second derivative implies the variation estimate. -/
theorem of_second_derivative (hs : Convex ℝ s) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ f) x)
    (hfirst : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ P)
    (hsecond : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Q) :
    DerivativeBoundsOn f s P Q :=
  ⟨hP, hQ, hf, hfirst,
    fun _ hx _ hy => hs.norm_image_sub_le_of_norm_fderiv_le hf' hsecond hx hy⟩

/-- Recover the pointwise bound in the interior. -/
theorem second (hf : DerivativeBoundsOn f s P Q) (hs : IsOpen s)
    {x : E} (hx : x ∈ s) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Q := by
  refine norm_fderiv_le_of_lip' ℝ hf.second_nonneg ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  exact hf.variation x hx y hy

/-- Mean value estimate for the map itself. -/
theorem image_sub (hf : DerivativeBoundsOn f s P Q) (hs : Convex ℝ s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : ‖f y - f x‖ ≤ P * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le hf.diff hf.first hx hy

/-- The second derivative cost of a composition is the sum of two terms.
The estimate follows by differencing the two products in the chain rule. -/
theorem comp (hg : DerivativeBoundsOn g t M N) (hf : DerivativeBoundsOn f s P Q)
    (hs : Convex ℝ s) (hmap : MapsTo f s t) :
    DerivativeBoundsOn (g ∘ f) s (M * P) (N * P ^ 2 + M * Q) := by
  refine ⟨mul_nonneg hg.first_nonneg hf.first_nonneg,
    add_nonneg (mul_nonneg hg.second_nonneg (sq_nonneg _))
      (mul_nonneg hg.first_nonneg hf.second_nonneg),
    fun x hx => (hg.diff _ (hmap hx)).comp x (hf.diff x hx), ?_, ?_⟩
  · intro x hx
    rw [fderiv_comp x (hg.diff _ (hmap hx)) (hf.diff x hx)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hg.first _ (hmap hx)) (hf.first x hx) (norm_nonneg _) hg.first_nonneg)
  intro x hx y hy
  rw [fderiv_comp y (hg.diff _ (hmap hy)) (hf.diff y hy),
    fderiv_comp x (hg.diff _ (hmap hx)) (hf.diff x hx)]
  let A := fderiv ℝ g (f y)
  let B := fderiv ℝ g (f x)
  let U := fderiv ℝ f y
  let V := fderiv ℝ f x
  have hAB : ‖A - B‖ ≤ N * (P * ‖y - x‖) :=
    (hg.variation _ (hmap hx) _ (hmap hy)).trans
      (mul_le_mul_of_nonneg_left (hf.image_sub hs hx hy) hg.second_nonneg)
  calc
    ‖A.comp U - B.comp V‖ = ‖(A - B).comp U + B.comp (U - V)‖ := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, sub_add_sub_cancel]
    _ ≤ ‖(A - B).comp U‖ + ‖B.comp (U - V)‖ := norm_add_le _ _
    _ ≤ ‖A - B‖ * ‖U‖ + ‖B‖ * ‖U - V‖ :=
      add_le_add ((A - B).opNorm_comp_le U) (B.opNorm_comp_le (U - V))
    _ ≤ N * (P * ‖y - x‖) * P + M * (Q * ‖y - x‖) :=
      add_le_add (mul_le_mul hAB (hf.first y hy) (norm_nonneg _)
        ((norm_nonneg _).trans hAB))
        (mul_le_mul (hg.first _ (hmap hx)) (hf.variation x hx y hy)
          (norm_nonneg _) hg.first_nonneg)
    _ = (N * P ^ 2 + M * Q) * ‖y - x‖ := by ring

/-- Only the values of a map on the open set enter the estimates. -/
theorem congr {u : E → F} (hf : DerivativeBoundsOn f s P Q) (hs : IsOpen s)
    (hu : EqOn u f s) : DerivativeBoundsOn u s P Q := by
  have hev : ∀ x ∈ s, u =ᶠ[𝓝 x] f := by
    intro x hx
    filter_upwards [hs.mem_nhds hx] with y hy
    exact hu hy
  have heq : ∀ x ∈ s, fderiv ℝ u x = fderiv ℝ f x := fun x hx => (hev x hx).fderiv_eq
  refine ⟨hf.first_nonneg, hf.second_nonneg,
    fun x hx => (hev x hx).differentiableAt_iff.mpr (hf.diff x hx), ?_, ?_⟩
  · intro x hx
    rw [heq x hx]
    exact hf.first x hx
  · intro x hx y hy
    rw [heq x hx, heq y hy]
    exact hf.variation x hx y hy

/-- A contraction fixing zero provides the margin used for interpolation. -/
theorem mapsTo_ball {c : E → E} (hc : DerivativeBoundsOn c (ball 0 1) P Q)
    (hP : 0 < P) (hfix : c 0 = 0) : MapsTo c (ball 0 1) (ball 0 P) := by
  intro x hx
  have h := hc.image_sub (convex_ball _ _) (mem_ball_self zero_lt_one) hx
  rw [hfix, sub_zero, sub_zero] at h
  rw [mem_ball, dist_zero_right] at hx ⊢
  exact h.trans_lt (mul_lt_of_lt_one_right hP hx)

end DerivativeBoundsOn

/-- Interpolate strictly inside the unit ball. The loss depends only on
the fixed margin `1 - q`. -/
theorem DerivativeBoundsOn.of_holder {v : E → F} {a θ q H : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ < 1) (hH : 0 ≤ H)
    (hq₀ : 0 ≤ q) (hq : q < 1) (ha : 0 ≤ a)
    (hv : ∀ x ∈ ball 0 1, DifferentiableAt ℝ v x)
    (hv' : ∀ x ∈ ball 0 1, DifferentiableAt ℝ (fderiv ℝ v) x)
    (hcurv : ∀ x ∈ ball 0 1, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ a)
    (hholder : ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1, ‖v y - v x‖ ≤ H * ‖y - x‖ ^ θ) :
    DerivativeBoundsOn v (ball 0 q) ((H + 1) / (1 - q) * (1 + a) ^ ((1 - θ) / (2 - θ))) a := by
  have hR := sub_pos.mpr hq
  have hsub : ball (0 : E) q ⊆ ball 0 1 := ball_subset_ball hq.le
  refine DerivativeBoundsOn.of_second_derivative (convex_ball _ _) (by positivity) ha
    (fun x hx => hv x (hsub hx)) (fun x hx => hv' x (hsub hx)) ?_
    (fun x hx => hcurv x (hsub hx))
  intro x hx
  have hsmall : closedBall x (1 - q) ⊆ ball 0 1 := by
    intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball] at hx ⊢
    linarith only [dist_triangle y x 0, hx, hy]
  exact fderiv_holder_interpolation_on_ball hθ₀ hθ hH ha hR (sub_le_self _ hq₀)
    (fun y hy => hv y (hsmall hy)) (fun y hy => hv' y (hsmall hy))
    (fun y hy => hcurv y (hsmall hy)) (fun y hy => hholder x (hsub hx) y (hsmall hy))

private theorem composition_power_cost {a W M N q r γ : ℝ} (ha : 0 ≤ a) (hW : 0 ≤ W)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hsmall : M * q ^ 2 ≤ 1 / 4) :
    (N * (W * (1 + a) ^ γ) ^ 2 + M * a) * q ^ 2 + M * (W * (1 + a) ^ γ) * r ≤
      a / 4 + (N * W ^ 2 * q ^ 2 + M * W * r) * (1 + a) ^ (γ + γ) := by
  have hhigh := mul_le_mul_of_nonneg_right hsmall ha
  have hp : 1 ≤ 1 + a := le_add_of_nonneg_right ha
  have hlow := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp (show γ ≤ γ + γ from le_add_of_nonneg_right hγ))
    (mul_nonneg (mul_nonneg hM hW) hr)
  rw [Real.rpow_add (by positivity : 0 < 1 + a)] at hlow ⊢
  linarith only [hhigh, hlow]

/-- The uniform bound for the second derivative. Here `W` is the coefficient
in the first derivative interpolation inequality, and `γ` its exponent. -/
noncomputable def secondOrderBound (M N q r W γ : ℝ) : ℝ :=
  2 * absorptionOffset (N * W ^ 2 * q ^ 2 + M * W * r) (γ + γ)

/-- The order-two case of the nonlinear absorption lemma on a real normed
space. The size `a i` is the least upper bound of the second derivative on
the open unit ball. Either chain hypothesis gives the same estimate. -/
theorem second_order_absorption {ι : Type*} (σ : ι → ι)
    (v : ι → E → F) (b : ι → F → F) (c : ι → E → E) (a : ι → ℝ)
    {M N q r θ H : ℝ} (hθ₀ : 0 < θ) (hθ : θ < 1) (hH : 0 ≤ H)
    (hq₀ : 0 < q) (hq : q < 1) (hsmall : M * q ^ 2 ≤ 1 / 4)
    (hb : ∀ i, DerivativeBoundsOn (b i) univ M N)
    (hc : ∀ i, DerivativeBoundsOn (c i) (ball 0 1) q r)
    (hfix : ∀ i, c i 0 = 0)
    (heq : ∀ i, EqOn (v i) (b i ∘ v (σ i) ∘ c i) (ball 0 1))
    (hv : ∀ i, ∀ x ∈ ball 0 1, DifferentiableAt ℝ (v i) x)
    (hv' : ∀ i, ∀ x ∈ ball 0 1, DifferentiableAt ℝ (fderiv ℝ (v i)) x)
    (hholder : ∀ i, ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1,
      ‖v i y - v i x‖ ≤ H * ‖y - x‖ ^ θ)
    (ha : ∀ i, IsLUB ((fun x => ‖fderiv ℝ (fderiv ℝ (v i)) x‖) '' ball 0 1) (a i))
    (hchain : ∀ i, SubexponentialChain σ a i ∨ ∃ p : ℕ, 0 < p ∧ σ^[p] i = i) :
    let W := (H + 1) / (1 - q)
    let γ := (1 - θ) / (2 - θ)
    let B := secondOrderBound M N q r W γ
    ∀ i, a i ≤ B ∧ ∀ x ∈ ball 0 1, ‖fderiv ℝ (v i) x‖ ≤ M * (W * (1 + B) ^ γ) * q := by
  intro W γ B i
  have hM := (hb i).first_nonneg
  have hN := (hb i).second_nonneg
  have hr := (hc i).second_nonneg
  have hW : 0 ≤ W := div_nonneg (by positivity : 0 ≤ H + 1) (sub_nonneg.mpr hq.le)
  have hd : 0 < 2 - θ := by linarith
  have hγ : 0 ≤ γ := div_nonneg (sub_nonneg.mpr hθ.le) hd.le
  have hη : γ + γ < 1 := by
    dsimp only [γ]
    rw [← add_div, div_lt_one hd]
    linarith
  have hub : ∀ j, ∀ x ∈ ball 0 1, ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ a j :=
    fun j x hx => (ha j).1 ⟨x, hx, rfl⟩
  have ha₀ : ∀ j, 0 ≤ a j :=
    fun j => (norm_nonneg (fderiv ℝ (fderiv ℝ (v j)) 0)).trans
      (hub j 0 (mem_ball_self zero_lt_one))
  let P := fun j => W * (1 + a j) ^ γ
  have hcomp : ∀ j, DerivativeBoundsOn (v j) (ball 0 1) (M * P (σ j) * q)
      ((N * (P (σ j)) ^ 2 + M * a (σ j)) * q ^ 2 + M * P (σ j) * r) := by
    intro j
    have hinter := DerivativeBoundsOn.of_holder hθ₀.le hθ hH hq₀.le hq (ha₀ (σ j))
      (hv (σ j)) (hv' (σ j)) (hub (σ j)) (hholder (σ j))
    have houter := (hb j).comp hinter (convex_ball _ _) (fun _ _ => mem_univ _)
    have hfull := houter.comp (hc j) (convex_ball _ _) ((hc j).mapsTo_ball hq₀ (hfix j))
    exact hfull.congr isOpen_ball (heq j)
  let C := N * W ^ 2 * q ^ 2 + M * W * r
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hstep : ∀ j, a j ≤ a (σ j) / 4 + C * (1 + a (σ j)) ^ (γ + γ) := by
    intro j
    apply (ha j).2
    rintro _ ⟨x, hx, rfl⟩
    exact ((hcomp j).second isOpen_ball hx).trans
      (composition_power_cost (ha₀ (σ j)) hW hM hr hγ hsmall)
  have hbound : ∀ j, a j ≤ B := by
    intro j
    rcases hchain j with hg | ⟨p, hp, hret⟩
    · exact subexponential_absorption hC hη ha₀ hstep hg
    · exact periodic_absorption hC hη ha₀ hstep hp hret
  refine ⟨hbound i, ?_⟩
  intro x hx
  refine ((hcomp i).first x hx).trans ?_
  apply mul_le_mul_of_nonneg_right _ hq₀.le
  apply mul_le_mul_of_nonneg_left _ hM
  apply mul_le_mul_of_nonneg_left _ hW
  exact Real.rpow_le_rpow (add_nonneg zero_le_one (ha₀ (σ i)))
    (add_le_add le_rfl (hbound (σ i))) hγ

end SmoothDynamics.RankOne
