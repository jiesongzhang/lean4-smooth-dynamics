/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Growth
public import SmoothDynamics.RankOne.Rescaling
public import SmoothDynamics.RankOne.SummableDerivatives
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison along contracting directions

In the smooth charts of §3, write `u j n` for the projected approximation
and `p j` for the comparison map. The estimates on the larger patches
`U j` begin at `n ≥ C (1 + |j|)`. No derivatives of `p j` are assumed.

On smaller open patches with a uniform interior radius we prove the
half-exponent estimate for consecutive differences, uniform convergence
of every derivative and polynomial bounds in `1 + |j|`. At each order the
polynomial degree for the limit can be taken to be the degree of the
original bound at that order, even if higher derivatives cost more.
-/

@[expose] public section

open Filter Metric
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

universe uE

variable {E F : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Interpolation with a common scale factor. Dividing by `L` before
interpolating keeps the dependence on the polynomial loss linear. -/
private theorem comparison_interpolation (k : ℕ) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : E → F) (x : E) (L m : ℝ), 0 < L → 0 < m → m ≤ 1 →
      (∀ y ∈ closedBall x R, ContDiffAt ℝ ∞ f y) →
      (∀ y ∈ closedBall x R, ‖iteratedFDeriv ℝ (k + k) f y‖ ≤ L) →
      (∀ y ∈ closedBall x R, ‖f y‖ ≤ L * m) →
      ‖iteratedFDeriv ℝ k f x‖ ≤ B * L * m ^ (1 / 2 : ℝ) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, zero_le_one, ?_⟩
    intro f x L m hL hm hm₁ _ _ hval
    rw [norm_iteratedFDeriv_zero, one_mul]
    refine (hval x (mem_closedBall_self hR.le)).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    exact (Real.rpow_one m).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by norm_num))
  let B := smallModelConstant k R 2 1
  refine ⟨|B|, abs_nonneg _, ?_⟩
  intro f x L m hL hm hm₁ hf htop hval
  have hx : x ∈ closedBall x R := mem_closedBall_self hR.le
  have hs (i : ℕ) (y : E) (hy : y ∈ closedBall x R) :
      ‖iteratedFDeriv ℝ i (L⁻¹ • f) y‖ = L⁻¹ * ‖iteratedFDeriv ℝ i f y‖ := by
    rw [iteratedFDeriv_const_smul_apply (a := L⁻¹) (i := i) ((hf y hy).of_le (by simp)),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  have hv (y : E) (hy : y ∈ closedBall x R) : ‖(L⁻¹ • f) y‖ ≤ m := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    exact (inv_mul_le_iff₀ hL).mpr (hval y hy)
  have hbound : ‖iteratedFDeriv ℝ k (L⁻¹ • f) x‖ ≤ B * m ^ (1 / 2 : ℝ) := by
    refine iteratedFDeriv_small_model_bound (f := L⁻¹ • f) (x := x)
      (j := k) (θ := 1) (C := 2) (K := 1)
      (Nat.pos_of_ne_zero hk) hm hm₁ zero_le_one zero_le_two zero_le_one hR hR₁
      (fun y hy => (hf y hy).const_smul L⁻¹) ?_ ?_
    · intro y hy
      rw [hs _ y hy]
      exact (inv_mul_le_one₀ hL).mpr (htop y hy)
    · intro y hy
      rw [Real.rpow_one, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hv y hy) (hv x hx))
  rw [hs k x hx] at hbound
  refine ((inv_mul_le_iff₀ hL).mp hbound).trans ?_
  rw [← mul_assoc, mul_comm L B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) hL.le)
    (Real.rpow_nonneg hm.le _)

/-- Uniform hypotheses in a family of charts. The chart domains may
depend on `j`. Only indices past the indicated threshold are used.
The ratio `q` in the application is `exp (-κ)`. -/
structure ComparisonApproximation (U : ℤ → Set E) (u : ℤ → ℕ → E → F) (p : ℤ → E → F)
    (C q : ℝ) : Prop where
  threshold_nonneg : 0 ≤ C
  ratio_pos : 0 < q
  ratio_lt_one : q < 1
  smooth : ∀ (j : ℤ) (n : ℕ), C * (1 + |(j : ℝ)|) ≤ n →
    ∀ x ∈ U j, ContDiffAt ℝ ∞ (u j n) x
  error : ∃ A : ℝ, 0 ≤ A ∧ ∃ e : ℕ, ∀ (j : ℤ) (n : ℕ), C * (1 + |(j : ℝ)|) ≤ n →
    ∀ x ∈ U j, dist (u j n x) (p j x) ≤ A * (1 + (n : ℝ)) ^ e * q ^ n
  /-- The zeroth order is included to bound the values of the limit as well. -/
  bounds : ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ,
    ∀ (j : ℤ) (n : ℕ), C * (1 + |(j : ℝ)|) ≤ n →
      ∀ x ∈ U j, ‖iteratedFDeriv ℝ k (u j n) x‖ ≤ A * (1 + (n : ℝ)) ^ d

namespace ComparisonApproximation

variable {U V : ℤ → Set E} {u : ℤ → ℕ → E → F} {p : ℤ → E → F} {C q R : ℝ}

/-- The exponential loss in `|j|` is absorbed by half of the exponential
contraction in `n`. Here `δ` is the displacement in the model, `θ` is the
Hölder exponent of the marking and the polynomial factor accounts for
pullback along the plaque. The smooth branch near each point may be
chosen on a neighborhood that shrinks with the index. -/
theorem of_displacement_and_germs {δ : ℤ → ℕ → E → ℝ} {κ σ θ A B : ℝ} {e : ℕ}
    {D : ℕ → ℝ} {d : ℕ → ℕ}
    (hκ : 0 < κ) (hσ : 0 ≤ σ) (hθ : 0 < θ) (hC : 0 ≤ C) (hcut : 2 * σ ≤ κ * C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : ∀ k, 0 ≤ D k)
    (hgerm : ∀ (j : ℤ) (n : ℕ), C * (1 + |(j : ℝ)|) ≤ n → ∀ x ∈ U j,
      ∃ g : E → F, u j n =ᶠ[𝓝 x] g ∧ ContDiffAt ℝ ∞ g x ∧
        ∀ k, ‖iteratedFDeriv ℝ k g x‖ ≤ D k * (1 + (n : ℝ)) ^ d k)
    (hδ : ∀ (j : ℤ) (n : ℕ), C * (1 + |(j : ℝ)|) ≤ n → ∀ x ∈ U j,
      0 ≤ δ j n x ∧ δ j n x ≤ B * Real.exp (σ * |(j : ℝ)| - κ * n) ∧
        dist (u j n x) (p j x) ≤ A * (1 + (n : ℝ)) ^ e * (δ j n x) ^ θ) :
    ComparisonApproximation U u p C (Real.exp (-(κ * θ / 2))) := by
  have hloc (j : ℤ) (n : ℕ) (hn : C * (1 + |(j : ℝ)|) ≤ n) (x : E) (hx : x ∈ U j) :
      ContDiffAt ℝ ∞ (u j n) x ∧
      ∀ k, ‖iteratedFDeriv ℝ k (u j n) x‖ ≤ D k * (1 + (n : ℝ)) ^ d k := by
    obtain ⟨g, heq, hg, hb⟩ := hgerm j n hn x hx
    refine ⟨hg.congr_of_eventuallyEq heq, ?_⟩
    intro k
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hb k
  refine ⟨hC, Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)),
    fun j n hn x hx => (hloc j n hn x hx).1,
    ⟨A * B ^ θ, mul_nonneg hA (Real.rpow_nonneg hB _), e, ?_⟩,
    fun k => ⟨D k, hD k, d k, fun j n hn x hx => (hloc j n hn x hx).2 k⟩⟩
  intro j n hn x hx
  obtain ⟨hd₀, hd, he⟩ := hδ j n hn x hx
  have hc := mul_le_mul_of_nonneg_right hcut (by positivity : 0 ≤ 1 + |(j : ℝ)|)
  have ht := mul_le_mul_of_nonneg_left hn hκ.le
  have hhalf : σ * |(j : ℝ)| - κ * n ≤ -(κ * n / 2) := by
    linarith only [hc, ht, hσ]
  have hp : (δ j n x) ^ θ ≤ B ^ θ * Real.exp (-(κ * θ / 2)) ^ n := by
    refine (Real.rpow_le_rpow hd₀ hd hθ.le).trans ?_
    rw [Real.mul_rpow hB (Real.exp_pos _).le, ← Real.exp_mul _ θ, ← Real.exp_nat_mul _ n]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hB _)
    linarith only [mul_le_mul_of_nonneg_right hhalf hθ.le]
  have hcoef : 0 ≤ A * (1 + (n : ℝ)) ^ e := by positivity
  refine he.trans ((mul_le_mul_of_nonneg_left hp hcoef).trans_eq ?_)
  ring

private theorem common_bound (h : ComparisonApproximation U u p C q) (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∃ d : ℕ, ∀ (j : ℤ) (n : ℕ), C * (1 + |(j : ℝ)|) ≤ n →
      ∀ x ∈ U j, ‖iteratedFDeriv ℝ k (u j n) x‖ ≤ A * (1 + (n : ℝ)) ^ d ∧
        dist (u j n x) (p j x) ≤ A * (1 + (n : ℝ)) ^ d * q ^ n := by
  obtain ⟨A, hA, d, ha⟩ := h.bounds k
  obtain ⟨B, hB, e, hb⟩ := h.error
  refine ⟨A + B + 1, by positivity, max d e, ?_⟩
  intro j n hn x hx
  have hone : 1 ≤ 1 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  constructor
  · exact (ha j n hn x hx).trans (mul_le_mul (by linarith only [hB])
      (pow_le_pow_right₀ hone (le_max_left d e)) (by positivity) (by positivity))
  · refine (hb j n hn x hx).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h.ratio_pos.le n))
    exact mul_le_mul (by linarith only [hA]) (pow_le_pow_right₀ hone (le_max_right d e))
      (by positivity) (by positivity)

/-- Interpolating the consecutive differences gives the square root of
the original ratio at every order, uniformly over all admissible pairs
of indices. -/
theorem increment (h : ComparisonApproximation U u p C q)
    (hR : 0 < R) (hsub : ∀ j, ∀ x ∈ V j, closedBall x R ⊆ U j) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ d : ℕ, ∀ (j : ℤ) (n : ℕ), C * (1 + |(j : ℝ)|) ≤ n →
      ∀ x ∈ V j, dist (iteratedFDeriv ℝ k (u j n) x) (iteratedFDeriv ℝ k (u j (n + 1)) x) ≤
        D * (1 + (n : ℝ)) ^ d * (q ^ (1 / 2 : ℝ)) ^ n := by
  let r := min R 1
  have hr : 0 < r := lt_min hR zero_lt_one
  obtain ⟨B, hB, hi⟩ := comparison_interpolation (E := E) (F := F) k hr (min_le_right _ _)
  obtain ⟨A, hA, d, hb⟩ := h.common_bound (k + k)
  refine ⟨B * (A * (1 + 2 ^ d)), by positivity, d, ?_⟩
  intro j n hn x hx
  have hnext : C * (1 + |(j : ℝ)|) ≤ ((n + 1 : ℕ) : ℝ) :=
    hn.trans (Nat.cast_le.mpr (Nat.le_succ n))
  have hs : closedBall x r ⊆ U j :=
    (closedBall_subset_closedBall (min_le_left R 1)).trans (hsub j x hx)
  have hf := h.smooth j n hn
  have hg := h.smooth j (n + 1) hnext
  let L := A * (1 + 2 ^ d) * (1 + (n : ℝ)) ^ d
  have hL : 0 < L := by unfold L; positivity
  have hsum : A * (1 + (n : ℝ)) ^ d + A * (1 + ((n + 1 : ℕ) : ℝ)) ^ d ≤ L := by
    have hsucc : 1 + ((n + 1 : ℕ) : ℝ) ≤ 2 * (1 + (n : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hsucc d) hA.le)).trans_eq ?_
    dsimp only [L]
    rw [mul_pow]
    ring
  have hq := h.ratio_pos
  have hid (i : ℕ) (y : E) (hy : y ∈ closedBall x r) :
      iteratedFDeriv ℝ i (u j n - u j (n + 1)) y =
        iteratedFDeriv ℝ i (u j n) y - iteratedFDeriv ℝ i (u j (n + 1)) y :=
    iteratedFDeriv_sub_apply (i := i) ((hf y (hs hy)).of_le (by simp))
      ((hg y (hs hy)).of_le (by simp))
  have htop (y : E) (hy : y ∈ closedBall x r) :
      ‖iteratedFDeriv ℝ (k + k) (u j n - u j (n + 1)) y‖ ≤ L := by
    rw [hid _ y hy]
    exact (norm_sub_le _ _).trans ((add_le_add (hb j n hn y (hs hy)).1
      (hb j (n + 1) hnext y (hs hy)).1).trans hsum)
  have hval (y : E) (hy : y ∈ closedBall x r) :
      ‖(u j n - u j (n + 1)) y‖ ≤ L * q ^ n := by
    rw [Pi.sub_apply, ← dist_eq_norm]
    refine (dist_triangle (u j n y) (p j y) (u j (n + 1) y)).trans ?_
    rw [dist_comm (p j y)]
    have hp : q ^ (n + 1) ≤ q ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hq.le _) h.ratio_lt_one.le
    have ht : dist (u j (n + 1) y) (p j y) ≤ A * (1 + ((n + 1 : ℕ) : ℝ)) ^ d * q ^ n :=
      (hb j (n + 1) hnext y (hs hy)).2.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    have hadd := mul_le_mul_of_nonneg_right hsum (pow_nonneg hq.le n)
    rw [add_mul] at hadd
    exact (add_le_add (hb j n hn y (hs hy)).2 ht).trans hadd
  have hest := hi (u j n - u j (n + 1)) x L (q ^ n) hL (pow_pos hq n)
    (pow_le_one₀ hq.le h.ratio_lt_one.le)
    (fun y hy => (hf y (hs hy)).sub (hg y (hs hy))) htop hval
  rw [hid k x (mem_closedBall_self hr.le)] at hest
  rw [dist_eq_norm, Real.rpow_pow_comm hq.le]
  simpa only [L, mul_assoc] using hest

set_option maxHeartbeats 600000 in
-- Normalizing the shifted polynomial times a geometric sequence exceeds the default budget.
private theorem summable_weight (D : ℝ) (d : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Summable (fun n : ℕ => D * (1 + (n : ℝ)) ^ d * r ^ n) := by
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr.le]
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one d hr')
  refine (h.mul_left (D / r)).congr ?_
  intro n
  rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℝ) 1, pow_succ]
  calc
    _ = D / r * r * ((1 + (n : ℝ)) ^ d * r ^ n) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hr.ne', mul_assoc]

private theorem summable_steps (h : ComparisonApproximation U u p C q)
    (hR : 0 < R) (hsub : ∀ j, ∀ x ∈ V j, closedBall x R ⊆ U j) (k : ℕ) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ (j : ℤ) (n : ℕ), C * (1 + |(j : ℝ)|) ≤ n → ∀ x ∈ V j,
        dist (iteratedFDeriv ℝ k (u j n) x) (iteratedFDeriv ℝ k (u j (n + 1)) x) ≤ b n := by
  obtain ⟨D, hD, d, hd⟩ := h.increment hR hsub k
  have hr := Real.rpow_pos_of_pos h.ratio_pos (1 / 2 : ℝ)
  refine ⟨fun n => D * (1 + (n : ℝ)) ^ d * (q ^ (1 / 2 : ℝ)) ^ n, ?_,
    summable_weight D d hr (Real.rpow_lt_one h.ratio_pos.le h.ratio_lt_one (by norm_num)), hd⟩
  intro n
  exact mul_nonneg (by positivity) (pow_nonneg hr.le n)

/-- Smoothness and uniform convergence of all derivatives.
For each `j` only the tail satisfying the hypothesis is used. The earlier
terms may be represented by arbitrary functions. -/
theorem smooth_limit [CompleteSpace F] (h : ComparisonApproximation U u p C q)
    (hR : 0 < R) (hV : ∀ j, IsOpen (V j))
    (hsub : ∀ j, ∀ x ∈ V j, closedBall x R ⊆ U j) :
    (∀ j, ContDiffOn ℝ ∞ (p j) (V j)) ∧
    ∀ (k : ℕ) (j : ℤ), TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (u j n))
      (iteratedFDeriv ℝ k (p j)) atTop (V j) := by
  choose b hb₀ hb hinc using h.summable_steps hR hsub
  let N : ℤ → ℕ := fun j => ⌈C * (1 + |(j : ℝ)|)⌉₊
  let v : ℤ → ℕ → E → F := fun j n => u j (max (N j) n)
  have hvalid (j : ℤ) (n : ℕ) (hn : N j ≤ n) : C * (1 + |(j : ℝ)|) ≤ n :=
    Nat.le_of_ceil_le hn
  have hvu (j : ℤ) : V j ⊆ U j := fun x hx => hsub j x hx (mem_closedBall_self hR.le)
  have hv (j : ℤ) (n : ℕ) : ContDiffOn ℝ ∞ (v j n) (V j) := by
    intro x hx
    exact (h.smooth j _ (hvalid j _ (le_max_left (N j) n)) x (hvu j hx)).contDiffWithinAt
  obtain ⟨A, _, e, he⟩ := h.error
  have hz := polynomial_geometric_tendsto A e h.ratio_pos.le h.ratio_lt_one
  have hlim (j : ℤ) : TendstoUniformlyOn (v j) (p j) atTop (V j) := by
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards [eventually_ge_atTop (N j), hz.eventually (gt_mem_nhds hε)] with n hn ht
    intro x hx
    dsimp only [v]
    rw [dist_comm, max_eq_right hn]
    exact (he j n (hvalid j n hn) x (hvu j hx)).trans_lt ht
  have hstep (j : ℤ) (k n : ℕ) (x : E) (hx : x ∈ V j) :
      dist (iteratedFDeriv ℝ k (v j n) x) (iteratedFDeriv ℝ k (v j (n + 1)) x) ≤ b k n := by
    dsimp only [v]
    by_cases hn : N j ≤ n
    · rw [max_eq_right hn, max_eq_right (hn.trans (Nat.le_succ n))]
      exact hinc k j n (hvalid j n hn) x hx
    · have ht : n < N j := lt_of_not_ge hn
      rw [max_eq_left ht.le, max_eq_left (Nat.succ_le_of_lt ht), dist_self]
      exact hb₀ k n
  have hreg (j : ℤ) := smooth_limit_of_summable_steps (f := v j) (g := p j) (hV j) (hv j)
    (hlim j) (fun k _ => ⟨b k, hb k, hstep j k⟩)
  refine ⟨fun j => (hreg j).1, ?_⟩
  intro k j
  refine ((hreg j).2 k).congr ?_
  filter_upwards [eventually_ge_atTop (N j)] with n hn
  intro x _
  dsimp only [v]
  rw [max_eq_right hn]

/-- Summing the increments does not cost another exponent or degree.
The estimate starts at the first admissible index. -/
private theorem tail_bound {Y : Type*} [MetricSpace Y] {w : ℕ → Y} {y : Y}
    {D r : ℝ} {d n : ℕ} (hD : 0 ≤ D) (hr : 0 < r) (hr₁ : r < 1)
    (hw : Tendsto w atTop (𝓝 y))
    (hstep : ∀ m ≥ n, dist (w m) (w (m + 1)) ≤ D * (1 + (m : ℝ)) ^ d * r ^ m) :
    dist (w n) y ≤ (∑' i : ℕ, D * (1 + (i : ℝ)) ^ d * r ^ i) * (1 + (n : ℝ)) ^ d * r ^ n := by
  let b : ℕ → ℝ := fun i => D * (1 + (i : ℝ)) ^ d * r ^ i
  let M := (1 + (n : ℝ)) ^ d * r ^ n
  have hb : Summable b := summable_weight D d hr hr₁
  have hinc (i : ℕ) : dist (w (i + n)) (w (i + 1 + n)) ≤ M * b i := by
    rw [Nat.add_right_comm i 1 n]
    refine (hstep (i + n) (Nat.le_add_left n i)).trans ?_
    have hp : 1 + ((i + n : ℕ) : ℝ) ≤ (1 + (i : ℝ)) * (1 + (n : ℝ)) := by
      rw [Nat.cast_add]
      linarith only [show 0 ≤ (i : ℝ) * n by positivity]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp d) hD)
      (pow_nonneg hr.le (i + n))).trans_eq ?_
    dsimp only [M, b]
    rw [mul_pow, pow_add]
    ring
  have ht : Tendsto (fun i => w (i + n)) atTop (𝓝 y) :=
    (tendsto_add_atTop_iff_nat n).mpr hw
  have htail := dist_le_tsum_of_dist_le_of_tendsto₀ (f := fun i => w (i + n))
    (fun i => M * b i) hinc (hb.mul_left M) ht
  rw [zero_add, tsum_mul_left] at htail
  refine htail.trans_eq ?_
  change M * (∑' i, b i) = (∑' i, b i) * (1 + (n : ℝ)) ^ d * r ^ n
  rw [mul_comm M, mul_assoc]

/-- A uniform rate for the actual error in order `k`. The estimate
holds simultaneously for every `j` allowed at time `n`. -/
theorem derivative_error [CompleteSpace F] (h : ComparisonApproximation U u p C q)
    (hR : 0 < R) (hV : ∀ j, IsOpen (V j))
    (hsub : ∀ j, ∀ x ∈ V j, closedBall x R ⊆ U j) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ d : ℕ, ∀ (j : ℤ) (n : ℕ), C * (1 + |(j : ℝ)|) ≤ n →
      ∀ x ∈ V j, dist (iteratedFDeriv ℝ k (u j n) x) (iteratedFDeriv ℝ k (p j) x) ≤
        D * (1 + (n : ℝ)) ^ d * (q ^ (1 / 2 : ℝ)) ^ n := by
  obtain ⟨A, hA, d, hinc⟩ := h.increment hR hsub k
  let r := q ^ (1 / 2 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos h.ratio_pos _
  have hr₁ : r < 1 := Real.rpow_lt_one h.ratio_pos.le h.ratio_lt_one (by norm_num)
  refine ⟨∑' i : ℕ, A * (1 + (i : ℝ)) ^ d * r ^ i, ?_, d, ?_⟩
  · exact tsum_nonneg fun _ => mul_nonneg (by positivity) (pow_nonneg hr.le _)
  intro j n hn x hx
  have ht := ((h.smooth_limit hR hV hsub).2 k j).tendsto_at hx
  exact tail_bound (w := fun i => iteratedFDeriv ℝ k (u j i) x) (n := n) (d := d)
    hA hr hr₁ ht fun m hm => hinc j m (hn.trans (Nat.cast_le.mpr hm)) x hx

/-- The derivative of order `k` on the limit chart has a bound of the
same polynomial degree in `1 + |j|` as the input bound in `1 + n` at
that order. Only the constant absorbs the summable tail. -/
theorem polynomial_bound [CompleteSpace F] (h : ComparisonApproximation U u p C q)
    (hR : 0 < R) (hV : ∀ j, IsOpen (V j))
    (hsub : ∀ j, ∀ x ∈ V j, closedBall x R ⊆ U j)
    (k : ℕ) {A : ℝ} {d : ℕ} (hA : 0 ≤ A)
    (ha : ∀ (j : ℤ) (n : ℕ), C * (1 + |(j : ℝ)|) ≤ n →
      ∀ x ∈ U j, ‖iteratedFDeriv ℝ k (u j n) x‖ ≤ A * (1 + (n : ℝ)) ^ d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (j : ℤ), ∀ x ∈ V j,
      ‖iteratedFDeriv ℝ k (p j) x‖ ≤ D * (1 + |(j : ℝ)|) ^ d := by
  obtain ⟨B, hB, e, herr⟩ := h.derivative_error hR hV hsub k
  let r := q ^ (1 / 2 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos h.ratio_pos _
  let b : ℕ → ℝ := fun i => B * (1 + (i : ℝ)) ^ e * r ^ i
  have hb : Summable b := summable_weight B e hr
    (Real.rpow_lt_one h.ratio_pos.le h.ratio_lt_one (by norm_num))
  have hb₀ (i : ℕ) : 0 ≤ b i := by dsimp only [b]; positivity
  have hC := h.threshold_nonneg
  have ht : 0 ≤ ∑' i, b i := tsum_nonneg hb₀
  refine ⟨A * (C + 2) ^ d + (∑' i, b i), add_nonneg (by positivity) ht, ?_⟩
  intro j x hx
  let N := ⌈C * (1 + |(j : ℝ)|)⌉₊
  have hN : C * (1 + |(j : ℝ)|) ≤ N := Nat.le_ceil _
  have hN' : 1 + (N : ℝ) ≤ (C + 2) * (1 + |(j : ℝ)|) := by
    have hceil : (N : ℝ) < C * (1 + |(j : ℝ)|) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hceil, abs_nonneg (j : ℝ)]
  have hdist := (herr j N hN x hx).trans (hb.le_tsum N (fun i _ => hb₀ i))
  rw [dist_comm, dist_eq_norm] at hdist
  have hfirst := ha j N hN x (hsub j x hx (mem_closedBall_self hR.le))
  calc
    ‖iteratedFDeriv ℝ k (p j) x‖
        ≤ ‖iteratedFDeriv ℝ k (u j N) x‖ + ∑' i, b i := by
          have hn := (norm_sub_norm_le (iteratedFDeriv ℝ k (p j) x)
            (iteratedFDeriv ℝ k (u j N) x)).trans hdist
          linarith only [hn]
    _ ≤ A * ((C + 2) * (1 + |(j : ℝ)|)) ^ d + (∑' i, b i) * (1 + |(j : ℝ)|) ^ d :=
      add_le_add (hfirst.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hN' d) hA))
        (le_mul_of_one_le_right ht (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))
    _ = _ := by rw [mul_pow, add_mul, mul_assoc]

/-- All-order form of the polynomial comparison estimate in §3. -/
theorem polynomial_bounds [CompleteSpace F] (h : ComparisonApproximation U u p C q)
    (hR : 0 < R) (hV : ∀ j, IsOpen (V j))
    (hsub : ∀ j, ∀ x ∈ V j, closedBall x R ⊆ U j) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ d : ℕ, ∀ (j : ℤ), ∀ x ∈ V j,
      ‖iteratedFDeriv ℝ k (p j) x‖ ≤ D * (1 + |(j : ℝ)|) ^ d := by
  obtain ⟨A, hA, d, ha⟩ := h.bounds k
  obtain ⟨D, hD, hd⟩ := h.polynomial_bound hR hV hsub k hA ha
  exact ⟨D, hD, d, hd⟩

/-- Subexponential growth along every fixed integer step, in either
direction. On unit balls this is precisely the derivative growth
hypothesis for the absorption argument. -/
theorem chain_growth [CompleteSpace F] (h : ComparisonApproximation U u p C q)
    (hR : 0 < R) (hV : ∀ j, IsOpen (V j))
    (hsub : ∀ j, ∀ x ∈ V j, closedBall x R ⊆ U j) (k : ℕ) (t i : ℤ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ n : ℕ, ∀ x ∈ V ((fun j : ℤ => j + t)^[n] i),
      ‖iteratedFDeriv ℝ k (p ((fun j : ℤ => j + t)^[n] i)) x‖ ≤ M * Real.exp (ε * n) := by
  obtain ⟨D, hD, d, hp⟩ := h.polynomial_bounds hR hV hsub k
  let J : ℕ → ℤ := fun n => (fun j : ℤ => j + t)^[n] i
  have hind (n : ℕ) : |(J n : ℝ)| ≤ |(i : ℝ)| + n * |(t : ℝ)| := by
    induction n with
    | zero => simp [J]
    | succ n ih =>
      have he : J (n + 1) = J n + t := Function.iterate_succ_apply' (fun j : ℤ => j + t) n i
      rw [he, Int.cast_add, Nat.cast_succ]
      refine (abs_add_le (J n : ℝ) (t : ℝ)).trans ((add_le_add ih le_rfl).trans_eq ?_)
      ring
  let A := 1 + |(i : ℝ)| + |(t : ℝ)|
  have hA : 0 < A := by dsimp only [A]; positivity
  let b : ℕ → ℝ := fun n => D * A ^ d * (1 + (n : ℝ)) ^ d * Real.exp (-ε) ^ n
  have hb : Summable b := summable_weight (D * A ^ d) d (Real.exp_pos (-ε))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  refine ⟨∑' n, b n, ?_⟩
  intro n x hx
  have hsize : 1 + |(J n : ℝ)| ≤ A * (1 + (n : ℝ)) := by
    dsimp only [A]
    linarith only [hind n, abs_nonneg (t : ℝ), show (0 : ℝ) ≤ n from Nat.cast_nonneg n,
      show 0 ≤ (n : ℝ) * |(i : ℝ)| by positivity]
  have hb₀ (m : ℕ) : 0 ≤ b m :=
    mul_nonneg (mul_nonneg (mul_nonneg hD (pow_nonneg hA.le d)) (by positivity))
      (pow_nonneg (Real.exp_pos _).le m)
  have hn : D * A ^ d * (1 + (n : ℝ)) ^ d * Real.exp (-ε) ^ n ≤ ∑' m, b m :=
    hb.le_tsum n (fun m _ => hb₀ m)
  rw [← Real.exp_nat_mul, mul_neg, mul_comm (n : ℝ) ε, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hn
  refine (hp (J n) x hx).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize d) hD).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact hn

end ComparisonApproximation

end SmoothDynamics.RankOne
