/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetRegularity
public import SmoothDynamics.RankOne.HigherChainRule
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Choose

/-!
# Taylor errors along iterates

If the derivatives of a map through order `d - 1` vanish at the origin, its
derivative of order `j` gains `d - j` powers of the distance to the origin.
In a term of the higher chain rule with `j` blocks, the derivatives of the
inner map supply the other `j` powers. Thus the same exponential rate works
at every derivative order, including orders larger than the jet degree.
-/

@[expose] public section

open Function
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A uniform scale `a` for the derivatives of the inner map combines with
vanishing of order `d` of the outer map to give scale `a ^ d`. -/
theorem scaled_chain_rule {f : E → F} {g : F → V} {x : E} (k d : ℕ)
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {A B : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (houter : ∀ j, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ A j * a ^ (d - j))
    (hinner : ∀ j, ‖iteratedFDeriv ℝ j f x‖ ≤ B j * a) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤
      (∑ c : OrderedFinpartition k, A c.length * ∏ i, B (c.partSize i)) * a ^ d := by
  rw [Finset.sum_mul]
  refine (chain_rule_norm_sum k hg hf).trans (Finset.sum_le_sum ?_)
  intro c _
  have hprod : (∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖) ≤
      ∏ i, B (c.partSize i) * a :=
    Finset.prod_le_prod₀ (fun i _ => norm_nonneg (iteratedFDeriv ℝ (c.partSize i) f x))
      (fun i _ => hinner (c.partSize i))
  refine (mul_le_mul (houter c.length) hprod
    (Finset.prod_nonneg fun i _ => norm_nonneg (iteratedFDeriv ℝ (c.partSize i) f x))
    (mul_nonneg (hA _) (pow_nonneg ha _))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_mul_mul_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha' (by omega))
    (mul_nonneg (hA _) (Finset.prod_nonneg fun _ _ => hB _))

/-- Uniform derivative bounds for a smooth map on a compact chart. -/
theorem compact_derivative_bounds {S : Set E} (hS : IsCompact S)
    {g : E → V} (hg : ∀ x ∈ S, ContDiffAt ℝ ∞ g x) :
    ∃ A : ℕ → ℝ, (∀ j, 0 ≤ A j) ∧
      ∀ j x, x ∈ S → ‖iteratedFDeriv ℝ j g x‖ ≤ A j := by
  have hb (j : ℕ) : ∃ C : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ j g x‖ ≤ C := by
    refine hS.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j g) ?_
    intro x hx
    exact ((hg x hx).differentiableAt_iteratedFDeriv
          (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j)).continuousAt.continuousWithinAt
  choose C hC using hb
  exact ⟨fun j => |C j|, fun _ => abs_nonneg _, fun j x hx => (hC j x hx).trans (le_abs_self _)⟩

/-- Smoothness of iterates on a forward invariant set, including its boundary. -/
theorem smooth_iterate_at {S : Set E} {f : E → E}
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (hmap : Set.MapsTo f S S)
    (n : ℕ) (x : E) (hx : x ∈ S) : ContDiffAt ℝ ∞ (f^[n]) x := by
  induction n generalizing x with
  | zero => exact contDiffAt_id
  | succ n ih => exact (ih (f x) (hmap hx)).comp x (hf x hx)

/-- Recover the powers of the radius by applying the mean value inequality
on successive segments. Truncated subtraction gives the usual boundedness
statement at and above the order of vanishing. -/
theorem flat_derivative_bounds {S : Set E} (hS : IsCompact S) (hs : Convex ℝ S)
    (h0 : (0 : E) ∈ S) {g : E → V} (hg : ∀ x ∈ S, ContDiffAt ℝ ∞ g x)
    {d : ℕ} (hflat : ∀ j < d, iteratedFDeriv ℝ j g 0 = 0) :
    ∃ A : ℕ → ℝ, (∀ j, 0 ≤ A j) ∧
      ∀ j x, x ∈ S → ‖iteratedFDeriv ℝ j g x‖ ≤ A j * ‖x‖ ^ (d - j) := by
  obtain ⟨C, hpos, hC⟩ := compact_derivative_bounds hS hg
  have hstep (n : ℕ) : ∀ j : ℕ, j + n = d →
      ∀ x ∈ S, ‖iteratedFDeriv ℝ j g x‖ ≤ C d * ‖x‖ ^ n := by
    induction n with
    | zero =>
      intro j hj x hx
      rw [pow_zero, mul_one, show j = d by omega]
      exact hC d x hx
    | succ n ih =>
      intro j hj x hx
      have hdiff (z : E) (hz : z ∈ segment ℝ 0 x) :
          DifferentiableAt ℝ (iteratedFDeriv ℝ j g) z :=
        (hg z (hs.segment_subset h0 hx hz)).differentiableAt_iteratedFDeriv
          (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j)
      have hder (z : E) (hz : z ∈ segment ℝ 0 x) :
          ‖fderiv ℝ (iteratedFDeriv ℝ j g) z‖ ≤ C d * ‖x‖ ^ n := by
        rw [norm_fderiv_iteratedFDeriv]
        refine (ih (j + 1) (by omega) z (hs.segment_subset h0 hx hz)).trans ?_
        have hzx : ‖z‖ ≤ ‖x‖ := by
          simpa only [sub_zero] using norm_sub_le_of_mem_segment hz
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzx n) (hpos d)
      have h := (convex_segment (0 : E) x).norm_image_sub_le_of_norm_fderiv_le hdiff hder
        (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
      rw [hflat j (by omega), sub_zero, sub_zero, mul_assoc, ← pow_succ] at h
      exact h
  refine ⟨fun j => C (max j d), fun j => hpos _, ?_⟩
  intro j x hx
  change ‖iteratedFDeriv ℝ j g x‖ ≤ C (max j d) * ‖x‖ ^ (d - j)
  rcases le_total j d with hj | hj
  · rw [max_eq_right hj]
    exact hstep (d - j) j (by omega) x hx
  · rw [max_eq_left hj, Nat.sub_eq_zero_of_le hj, pow_zero, mul_one]
    exact hC j x hx

universe uE

/-- The untransported bounds required for smooth convergence follow from
a single finite vanishing condition and the contraction of the iterates
in each derivative order. The exponent `d` here is the degree plus one. -/
theorem jetTaylorError_derivative_bounds {E V : Type uE}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set E} (hS : IsCompact S) (hs : Convex ℝ S) (h0 : (0 : E) ∈ S)
    {f : E → E} {T : V ≃L[ℝ] V} {u : E → V}
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) (hmap : Set.MapsTo f S S)
    (hu : ∀ x ∈ S, ContDiffAt ℝ ∞ u x)
    {d : ℕ} (hflat : ∀ j < d, iteratedFDeriv ℝ j (jetTaylorError f T u 0) 0 = 0)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j)
    (hiter : ∀ j n x, x ∈ S → ‖iteratedFDeriv ℝ j (f^[n]) x‖ ≤ B j * c ^ n) :
    ∃ D : ℕ → ℝ, ∀ k n x, x ∈ S →
      ‖iteratedFDeriv ℝ k (jetTaylorError f T u n) x‖ ≤ D k * (c ^ d) ^ n := by
  let g := jetTaylorError f T u 0
  have hg (x : E) (hx : x ∈ S) : ContDiffAt ℝ ∞ g x :=
    (T.contDiff.contDiffAt.comp x (hu x hx)).sub ((hu (f x) (hmap hx)).comp x (hf x hx))
  obtain ⟨A, hA, houter⟩ := flat_derivative_bounds hS hs h0 hg hflat
  let M := fun j => A j * B 0 ^ (d - j)
  have hM (j : ℕ) : 0 ≤ M j := mul_nonneg (hA j) (pow_nonneg (hB 0) _)
  refine ⟨fun k => ∑ b : OrderedFinpartition k, M b.length * ∏ i, B (b.partSize i), ?_⟩
  intro k n x hx
  have hn : f^[n] x ∈ S := hmap.iterate n hx
  have hbound : ‖f^[n] x‖ ≤ B 0 * c ^ n := by
    simpa only [norm_iteratedFDeriv_zero] using hiter 0 n x hx
  have ho (j : ℕ) : ‖iteratedFDeriv ℝ j g (f^[n] x)‖ ≤ M j * (c ^ n) ^ (d - j) := by
    refine (houter j _ hn).trans ?_
    rw [show M j = A j * B 0 ^ (d - j) from rfl, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hbound (d - j)) (hA j)
  rw [← pow_mul, Nat.mul_comm d n, pow_mul]
  exact scaled_chain_rule k d (hg _ hn) (smooth_iterate_at hf hmap n x hx) (pow_nonneg hc n)
    (pow_le_one₀ hc hc') hM hB ho (fun j => hiter j n x hx)

end SmoothDynamics.RankOne
