/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PatchMarkov
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith

/-!
# Approximating a curved arc by a polynomial path

The polynomial used on a patch may depend on its scale, with no
coefficient bound. We interpolate its restriction to a polynomial
path before using the Lipschitz estimate on the patch. This avoids
differentiating its composition with a curved arc.
-/

@[expose] public section

open Polynomial Finset Metric Set
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sum of at most `m` vector multiples of scalar polynomials of
degree at most `m`. The coarse degree bound is convenient for iteration. -/
def PolynomialArc (m : ℕ) (γ : ℝ → E) : Prop :=
  ∃ (q : ℕ → ℝ[X]) (v : ℕ → E), (∀ j < m, (q j).natDegree ≤ m) ∧
    ∀ t, γ t = ∑ j ∈ Finset.range m, (q j).eval t • v j

/-- Eliminate one vector coefficient at a time by line interpolation.
The uniform bound on the degree is the only information about the
resulting polynomial used in the regularity argument. -/
private theorem patch_sum {N : ℕ} {p : E → ℝ} (hp : PatchPolynomial N p)
    (a : AxisInterpolation.Rule N) (q : ℕ → ℝ[X]) (v : ℕ → E) (m n : ℕ)
    (h : ∀ j < n, (q j).natDegree ≤ m) (x : E) :
    ∃ b : ℝ[X], b.natDegree ≤ n * (N * m) ∧
      ∀ t, p (x + ∑ j ∈ Finset.range n, (q j).eval t • v j) = b.eval t := by
  induction n generalizing x with
  | zero => exact ⟨C (p x), by simp, fun _ ↦ by simp⟩
  | succ n ih =>
    choose b hd he using fun i ↦ ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) (x + a.node i • v n)
    refine ⟨∑ i, b i * (a.weight i).comp (q n), natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
    · intro i _
      rw [Nat.succ_mul]
      refine natDegree_mul_le.trans (Nat.add_le_add (hd i) ?_)
      rw [natDegree_comp]
      exact Nat.mul_le_mul (a.degree i) (h n (Nat.lt_succ_self _))
    · intro t
      rw [sum_range_succ, ← add_assoc, hp.on_line a, eval_finsetSum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [eval_mul, eval_comp, ← he, add_right_comm]

theorem PatchPolynomial.on_arc {N m : ℕ} {p : E → ℝ} {γ : ℝ → E}
    (hp : PatchPolynomial N p) (h : PolynomialArc m γ) :
    ∃ b : ℝ[X], b.natDegree ≤ m * (N * m) ∧ ∀ t, p (γ t) = b.eval t := by
  obtain ⟨q, v, hd, he⟩ := h
  obtain ⟨a⟩ := AxisInterpolation.exists_rule N
  obtain ⟨b, hb, hq⟩ := patch_sum hp a q v m m hd 0
  exact ⟨b, hb, fun t ↦ by rw [he]; simpa only [zero_add] using hq t⟩

theorem PolynomialArc.scalar {m : ℕ} {γ : ℝ → ℝ} (h : PolynomialArc m γ) :
    ∃ b : ℝ[X], b.natDegree ≤ m ∧ ∀ t, γ t = b.eval t := by
  obtain ⟨q, v, hd, he⟩ := h
  refine ⟨∑ i ∈ Finset.range m, C (v i) * q i,
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_le _ _).trans (hd i (mem_range.mp hi)), ?_⟩
  intro t
  rw [he, eval_finsetSum]
  exact sum_congr rfl fun i _ ↦ by rw [eval_mul, eval_C, smul_eq_mul, mul_comm]

/-- Taylor expansion from the left endpoint works simultaneously on
both halves of the interval, including for vector-valued curves. -/
theorem arc_approximation {γ : ℝ → E} {n : ℕ} {R r M : ℝ} (hr : 0 < r)
    (hrR : r < R) (hM : 0 ≤ M) (hs : ContDiffOn ℝ ∞ γ (ball 0 R))
    (hb : ∀ t ∈ ball (0 : ℝ) R, ‖iteratedFDeriv ℝ (n + 1) γ t‖ ≤ M) :
    ∃ g : ℝ → E, PolynomialArc (n + 1) g ∧
      ∀ t : ℝ, |t| ≤ r → ‖γ t - g t‖ ≤ M * 2 ^ (n + 1) * r ^ (n + 1) := by
  have hint : Icc (-r) r ⊆ ball (0 : ℝ) R := by
    intro t ht
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt hrR
  have hd : ∀ t ∈ Icc (-r) r, ‖iteratedDerivWithin (n + 1) γ (Icc (-r) r) t‖ ≤ M := by
    intro t ht
    have h : ContDiffAt ℝ (↑(n + 1 : ℕ)) γ t :=
      (hs.contDiffAt (isOpen_ball.mem_nhds (hint ht))).of_le (by simp)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (by linarith : -r < r)) h ht]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simpa using hb t (hint ht)
  refine ⟨taylorWithinEval γ n (Icc (-r) r) (-r), ?_, fun t ht ↦ ?_⟩
  · refine ⟨fun j ↦ C (j.factorial : ℝ)⁻¹ * (X - C (-r)) ^ j,
      fun j ↦ iteratedDerivWithin j γ (Icc (-r) r) (-r), fun j hj ↦ ?_, fun t ↦ ?_⟩
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact hj.le
    · rw [taylor_within_apply]
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  · have hmem : t ∈ Icc (-r) r := abs_le.mp ht
    have ht0 : 0 ≤ t - -r := sub_nonneg.mpr hmem.1
    have ht1 : t - -r ≤ 2 * r := by linarith [hmem.2]
    refine (taylor_mean_remainder_bound (n := n) ((hs.mono hint).of_le (by simp)) hmem hd).trans ?_
    have hn : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    refine (div_le_self (by positivity) hn).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht1 _) hM

end SmoothDynamics.RankOne
