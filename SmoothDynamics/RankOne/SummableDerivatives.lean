/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SimpRw

/-!
# Uniform convergence of all derivatives from summable increments

On an open set, summable uniform bounds on the successive changes of the
derivatives imply smooth convergence once the values converge uniformly.
The derivatives themselves converge in operator norm. The proof takes one
derivative at a time and uses completeness only to construct its limit.
-/

@[expose] public section

open Filter
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

private theorem exists_uniform_limit_of_summable_steps {X Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] {s : Set X} {f : ℕ → X → Y} {b : ℕ → ℝ}
    (hb : Summable b) (hd : ∀ n x, x ∈ s → dist (f n x) (f (n + 1) x) ≤ b n) :
    ∃ g : X → Y, TendstoUniformlyOn f g atTop s := by
  have hp : ∀ x, ∃ y, x ∈ s → Tendsto (fun n => f n x) atTop (𝓝 y) := by
    intro x
    by_cases hx : x ∈ s
    · have hc : CauchySeq (fun n => f n x) :=
        cauchySeq_of_dist_le_of_summable (f := fun i => f i x) b (fun n => hd n x hx) hb
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨y, fun _ => hy⟩
    · exact ⟨f 0 x, fun h => (hx h).elim⟩
  choose g hg using hp
  refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [(tendsto_sum_nat_add b).eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  have h := dist_le_tsum_of_dist_le_of_tendsto (f := fun i => f i x) b
    (fun i => hd i x hx) hb (hg x hx) n
  rw [dist_comm]
  refine h.trans_lt ?_
  simp_rw [Nat.add_comm n]
  exact hn

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}

theorem dist_iteratedFDeriv_zero (f g : E → F) (x : E) :
    dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 g x) = dist (f x) (g x) := by
  rw [dist_eq_norm, dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
    Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

theorem dist_iteratedFDeriv_succ (k : ℕ) (f g : E → F) (x : E) :
    dist (iteratedFDeriv ℝ (k + 1) f x) (iteratedFDeriv ℝ (k + 1) g x) =
      dist (iteratedFDeriv ℝ k (fderiv ℝ f) x) (iteratedFDeriv ℝ k (fderiv ℝ g) x) := by
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  exact (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.isometry.dist_eq _ _

private theorem smooth_limit_of_steps_aux (hs : IsOpen s) (k : ℕ) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {f : ℕ → E → V} {g : E → V},
      (∀ n, ContDiffOn ℝ ∞ (f n) s) → TendstoUniformlyOn f g atTop s →
      (∀ i : ℕ, 0 < i → ∃ b : ℕ → ℝ, Summable b ∧ ∀ n x, x ∈ s →
        dist (iteratedFDeriv ℝ i (f n) x) (iteratedFDeriv ℝ i (f (n + 1)) x) ≤ b n) →
      ContDiffOn ℝ k g s ∧
        TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (f n)) (iteratedFDeriv ℝ k g) atTop s := by
  induction k with
  | zero =>
    intro V _ _ _ f g hf hlim _
    constructor
    · rw [Nat.cast_zero, contDiffOn_zero]
      have hc : ∀ᶠ n in atTop, ContinuousOn (f n) s :=
        Eventually.of_forall fun n => (hf n).continuousOn
      exact hlim.continuousOn hc.frequently
    · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with n hn
      intro x hx
      rw [dist_iteratedFDeriv_zero]
      exact hn x hx
  | succ k ih =>
    intro V _ _ _ f g hf hlim hd
    have hfd (n : ℕ) := (contDiffOn_infty_iff_fderiv_of_isOpen hs).mp (hf n)
    obtain ⟨b, hb, hstep⟩ := hd (0 + 1) (by decide)
    have hstep' : ∀ n x, x ∈ s →
        dist (fderiv ℝ (f n) x) (fderiv ℝ (f (n + 1)) x) ≤ b n := by
      intro n x hx
      have ht := hstep n x hx
      rw [dist_iteratedFDeriv_succ, dist_iteratedFDeriv_zero] at ht
      exact ht
    obtain ⟨D, hD⟩ := exists_uniform_limit_of_summable_steps
      (f := fun n => fderiv ℝ (f n)) (s := s) hb hstep'
    have hder : ∀ x ∈ s, HasFDerivAt g (D x) x := by
      intro x hx
      exact hasFDerivAt_of_tendstoUniformlyOn (f := f) hs hD
        (fun n y hy => ((hfd n).1.differentiableAt (hs.mem_nhds hy)).hasFDerivAt)
        (fun y hy => hlim.tendsto_at hy) hx
    have hlim' : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ g) atTop s :=
      hD.congr_right (fun x hx => (hder x hx).fderiv.symm)
    have hi : ContDiffOn ℝ k (fderiv ℝ g) s ∧ TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fderiv ℝ (f n)))
        (iteratedFDeriv ℝ k (fderiv ℝ g)) atTop s := by
      refine ih (V := E →L[ℝ] V) (f := fun n => fderiv ℝ (f n)) (g := fderiv ℝ g)
        (fun n => (hfd n).2) hlim' ?_
      intro i _
      obtain ⟨a, ha, h⟩ := hd (i + 1) (Nat.succ_pos i)
      refine ⟨a, ha, ?_⟩
      intro n x hx
      exact (dist_iteratedFDeriv_succ i (f n) (f (n + 1)) x).symm.trans_le (h n x hx)
    constructor
    · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
      exact ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, hi.1⟩
    · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hi.2 ε hε] with n hn
      intro x hx
      rw [dist_iteratedFDeriv_succ]
      exact hn x hx

/-- Uniform convergence in every derivative norm on the original open
set. Compactness of its closure is unnecessary. -/
theorem smooth_limit_of_summable_steps [CompleteSpace F] {f : ℕ → E → F} {g : E → F}
    (hs : IsOpen s) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) s)
    (hlim : TendstoUniformlyOn f g atTop s)
    (hd : ∀ i : ℕ, 0 < i → ∃ b : ℕ → ℝ, Summable b ∧ ∀ n x, x ∈ s →
      dist (iteratedFDeriv ℝ i (f n) x) (iteratedFDeriv ℝ i (f (n + 1)) x) ≤ b n) :
    ContDiffOn ℝ ∞ g s ∧ ∀ k : ℕ, TendstoUniformlyOn
      (fun n => iteratedFDeriv ℝ k (f n)) (iteratedFDeriv ℝ k g) atTop s := by
  have h (k : ℕ) := smooth_limit_of_steps_aux hs k hf hlim hd
  exact ⟨contDiffOn_infty.mpr fun k => (h k).1, fun k => (h k).2⟩

end SmoothDynamics.RankOne
