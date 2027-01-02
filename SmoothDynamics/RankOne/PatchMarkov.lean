/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PatchPolynomial
public import SmoothDynamics.RankOne.AxisWeights
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Interior derivative bounds from one-dimensional interpolation

On each line the first derivative is a fixed linear combination of
values at finitely many points. This gives the first-order estimate
and proves that a directional derivative still has bounded degree on
every line. Iteration gives bounds independent of dimension.
-/

@[expose] public section

open Polynomial Finset Metric Set
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {p : E → ℝ}

namespace PatchPolynomial

/-- Interpolation along any line, including a constant line. -/
theorem on_line (hp : PatchPolynomial N p) (a : AxisInterpolation.Rule N) (x v : E) (t : ℝ) :
    p (x + t • v) = ∑ i, p (x + a.node i • v) * (a.weight i).eval t := by
  obtain ⟨q, hq, he⟩ := hp.line x v
  simp_rw [he]
  exact a.reproduce q hq t

theorem derivative_nodes (hp : PatchPolynomial N p) (a : AxisInterpolation.Rule N) (x v : E) :
    fderiv ℝ p x v = ∑ i, (a.weight i).derivative.eval 0 * p (x + a.node i • v) := by
  let q : ℝ[X] := ∑ i, C (p (x + a.node i • v)) * a.weight i
  have hd : HasDerivAt (fun t : ℝ ↦ p (x + t • v)) (fderiv ℝ p x v) 0 :=
    (hp.smooth.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
  have he : (fun t : ℝ ↦ p (x + t • v)) = fun t ↦ q.eval t := by
    funext t
    simpa only [q, eval_finsetSum, eval_mul, eval_C] using hp.on_line a x v t
  rw [he] at hd
  rw [hd.unique (q.hasDerivAt 0)]
  simp only [q, derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem directional (hp : PatchPolynomial N p) (v : E) :
    PatchPolynomial N (fun y ↦ fderiv ℝ p y v) := by
  obtain ⟨a⟩ := AxisInterpolation.exists_rule N
  refine ⟨(hp.smooth.fderiv_right (by simp)).clm_apply contDiff_const, fun x w ↦ ?_⟩
  choose q hq he using fun i ↦ hp.line (x + a.node i • v) w
  refine ⟨∑ i, C ((a.weight i).derivative.eval 0) * q i,
    natDegree_sum_le_of_forall_le _ _ (fun i _ ↦ (natDegree_C_mul_le _ _).trans (hq i)), ?_⟩
  intro t
  rw [hp.derivative_nodes a, eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, ← he, add_right_comm]

private theorem bound_first (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : E → ℝ}, PatchPolynomial N p → ∀ {x : E} {r M : ℝ},
      0 < r → 0 ≤ M → (∀ z ∈ ball x r, |p z| ≤ M) →
        ∀ y ∈ ball x (r / 2), ∀ v : E, |fderiv ℝ p y v| ≤ C * M * ‖v‖ / r := by
  obtain ⟨a⟩ := AxisInterpolation.exists_rule N
  let K := ∑ i, |(a.weight i).derivative.eval 0|
  have hk : 0 ≤ K := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨2 * (K + 1), by positivity, ?_⟩
  intro p hp x r M hr hM hb y hy v
  by_cases h : v = 0
  · simp [h]
  have hv := norm_pos_iff.mpr h
  let t := r / (2 * ‖v‖)
  have ht : 0 < t := by unfold t; positivity
  have htv : ‖t • v‖ = r / 2 := by rw [norm_smul, Real.norm_of_nonneg ht.le]; unfold t; field_simp
  have ha (i) : y + a.node i • t • v ∈ ball x r := by
    have hd : dist (y + a.node i • t • v) y ≤ r / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, htv, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (by positivity) (a.inside i)
    exact mem_ball.mpr ((dist_triangle _ y _).trans_lt (by linarith [mem_ball.mp hy]))
  have hf : t * |fderiv ℝ p y v| ≤ (K + 1) * M := by
    calc
      _ = |fderiv ℝ p y (t • v)| := by rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos ht]
      _ ≤ K * M := by
        rw [hp.derivative_nodes a]
        unfold K
        rw [Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hb _ (ha i)) (abs_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hM
  apply (mul_le_mul_iff_right₀ ht).mp
  convert hf using 1
  unfold t
  field_simp

/-- A bound at the center. At each step the ball halves before
estimating the next directional derivative. -/
private theorem bound_center (N j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : E → ℝ}, PatchPolynomial N p → ∀ {x : E} {r M : ℝ},
      0 < r → 0 ≤ M → (∀ z ∈ ball x r, |p z| ≤ M) →
        ‖iteratedFDeriv ℝ j p x‖ ≤ C * M / r ^ j := by
  induction j with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro p hp x r M hr hM hb
    simpa using hb x (mem_ball_self hr)
  | succ j ih =>
    obtain ⟨A, hA, ha⟩ := ih
    obtain ⟨B, hB, hb⟩ := bound_first (E := E) N
    refine ⟨A * B * 2 ^ j, by positivity, ?_⟩
    intro p hp x r M hr hM hc
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    let v := m (Fin.last j)
    have he := ha (hp.directional v) (x := x) (r := r / 2) (M := B * M * ‖v‖ / r)
      (by positivity) (by positivity) (fun y hy ↦ hb hp hr hM hc y hy v)
    have hd : ContDiff ℝ ∞ (fderiv ℝ p) := hp.smooth.fderiv_right (by simp)
    rw [iteratedFDeriv_succ_apply_right,
      ← iteratedFDeriv_clm_apply_const_apply hd (by simp)]
    refine ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right he (by positivity))).trans ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.init_def, v, div_pow, pow_succ]
    exact le_of_eq (by field_simp)

end PatchPolynomial

/-- Interior Markov estimate, uniform over the center, scale and
all polynomials of a given degree. -/
theorem patch_markov (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : E → ℝ}, PatchPolynomial N p → ∀ {x : E} {r M : ℝ},
      0 < r → 0 ≤ M → (∀ z ∈ ball x r, |p z| ≤ M) →
        ∀ y ∈ ball x (r / 2), ‖iteratedFDeriv ℝ j p y‖ ≤ C * M / r ^ j := by
  obtain ⟨A, hA, ha⟩ := PatchPolynomial.bound_center (E := E) N j
  refine ⟨A * 2 ^ j, by positivity, ?_⟩
  intro p hp x r M hr hM hb y hy
  have hh : ball y (r / 2) ⊆ ball x r := fun z hz ↦
    mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith [mem_ball.mp hz, mem_ball.mp hy]))
  refine (ha hp (x := y) (r := r / 2) (by positivity) hM (fun z hz ↦ hb z (hh hz))).trans ?_
  rw [div_pow]
  exact le_of_eq (by field_simp)

end SmoothDynamics.RankOne
