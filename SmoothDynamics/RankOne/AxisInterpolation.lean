/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.AxisWeights
public import SmoothDynamics.RankOne.PatchPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-!
# From segment estimates to a polynomial on the cube

This is the interpolation step of the spanning plaques lemma (§3.5).
Freeze one coordinate at a time at the nodes of a fixed Lagrange rule.
The degree bound increases by at most the segment degree at each step.
No regularity in the choice of segment approximants is required.
-/

@[expose] public section

open Function Finset Polynomial
open scoped ContDiff

namespace SmoothDynamics.RankOne

namespace AxisInterpolation

variable {d m n : ℕ}

private theorem affine_degree (x v : ℝ) :
    (C x + X * C v).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_)) <;> simp

/-- Combining the interpolants on the parallel slices adds at most
`m` to the total degree, even on lines not parallel to any axis. -/
theorem Rule.combine (R : Rule m) (i : Fin d)
    (q : Fin (m + 1) → (Fin d → ℝ) → ℝ)
    (hq : ∀ j, PatchPolynomial n (q j)) :
    PatchPolynomial (n + m) (fun t ↦ ∑ j, q j t * (R.weight j).eval (t i)) := by
  constructor
  · refine ContDiff.sum fun j _ ↦ (hq j).smooth.mul ?_
    have h : ContDiff ℝ ∞ (fun t : ℝ ↦ (R.weight j).eval t) := by
      exact (R.weight j).contDiff_aeval (𝕜 := ℝ) ∞
    exact h.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
  · intro x v
    choose p hd he using fun j ↦ (hq j).line x v
    let a := C (x i) + X * C (v i)
    refine ⟨∑ j, p j * (R.weight j).comp a, ?_, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      refine natDegree_mul_le.trans (Nat.add_le_add (hd j) (natDegree_comp_le.trans ?_))
      simpa only [Nat.mul_one] using Nat.mul_le_mul (R.degree j) (affine_degree (x i) (v i))
    · intro t
      rw [eval_finsetSum]
      exact sum_congr rfl fun j _ ↦ by
        simp only [he, eval_mul, eval_comp, a, eval_add, eval_X, eval_C, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]

theorem update_unit {t : Fin d → ℝ} (ht : ‖t‖ ≤ 1) (i : Fin d)
    {u : ℝ} (hu : |u| ≤ 1) : ‖update t i u‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
  by_cases h : j = i
  · simpa only [h, update_self, Real.norm_eq_abs] using hu
  · rw [update_of_ne h]
    exact le_trans (norm_le_pi_norm t j) ht

/-- It suffices that the function depend on a given set of coordinates
and admit the stated approximants in those directions. -/
theorem Rule.on_axes (R : Rule m) (s : Finset (Fin d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (Fin d → ℝ) → ℝ, ∀ ε : ℝ, 0 ≤ ε →
      (∀ t u, (∀ i ∈ s, t i = u i) → f t = f u) →
      (∀ i ∈ s, ∀ t : Fin d → ℝ, ‖t‖ ≤ 1 → ∃ p : ℝ[X], p.natDegree ≤ m ∧
        ∀ u : ℝ, |u| ≤ 1 → |f (update t i u) - p.eval u| ≤ ε) →
      ∃ q, PatchPolynomial (s.card * m) q ∧ ∀ t, ‖t‖ ≤ 1 → |f t - q t| ≤ C * ε := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_lt_one, fun f ε hε hf _ ↦ ⟨_, PatchPolynomial.constant _ (f 0), ?_⟩⟩
    intro t _
    rw [hf t 0 (by simp), sub_self, abs_zero, one_mul]
    exact hε
  | @insert i s hi ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨1 + (1 + C) * R.bound,
      add_pos zero_lt_one (mul_pos (add_pos zero_lt_one hC) R.pos), ?_⟩
    intro f ε hε hf hs
    let g := fun (j : Fin (m + 1)) (t : Fin d → ℝ) ↦ f (update t i (R.node j))
    have hq (j : Fin (m + 1)) :
        ∃ q, PatchPolynomial (s.card * m) q ∧ ∀ t, ‖t‖ ≤ 1 → |g j t - q t| ≤ C * ε := by
      apply h _ _ hε
      · intro t u htu
        apply hf
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · simp
        · have hki : k ≠ i := fun hki ↦ hi (hki ▸ hk)
          rw [update_of_ne hki, update_of_ne hki, htu k hk]
      · intro k hk t ht
        have hki : k ≠ i := fun hki ↦ hi (hki ▸ hk)
        obtain ⟨p, hp, he⟩ := hs k (mem_insert_of_mem hk) _ (update_unit ht i (R.inside j))
        refine ⟨p, hp, fun u hu ↦ ?_⟩
        dsimp only [g]
        rw [update_comm hki]
        exact he u hu
    choose q hpol herr using hq
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    refine ⟨_, R.combine i q hpol, fun t ht ↦ ?_⟩
    obtain ⟨p, hp, he⟩ := hs i (mem_insert_self _ _) t ht
    have ht' : |t i| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact le_trans (norm_le_pi_norm t i) ht
    have hstep := R.estimate hε (mul_nonneg hC.le hε) hp he (fun j ↦ q j t)
      (fun j ↦ herr j t ht) ht'
    rw [update_eq_self] at hstep
    exact hstep.trans_eq (by ring)

end AxisInterpolation

/-- Uniform tensor interpolation on the closed unit cube with the
supremum norm. The loss is independent of the function and the error. -/
theorem exists_axis_bound (d m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (Fin d → ℝ) → ℝ, ∀ ε : ℝ, 0 ≤ ε →
      (∀ i : Fin d, ∀ t : Fin d → ℝ, ‖t‖ ≤ 1 → ∃ p : ℝ[X], p.natDegree ≤ m ∧
        ∀ u : ℝ, |u| ≤ 1 → |f (update t i u) - p.eval u| ≤ ε) →
      ∃ q, PatchPolynomial (d * m) q ∧ ∀ t, ‖t‖ ≤ 1 → |f t - q t| ≤ C * ε := by
  obtain ⟨R⟩ := AxisInterpolation.exists_rule m
  obtain ⟨C, hC, h⟩ := R.on_axes (univ : Finset (Fin d))
  rw [card_univ, Fintype.card_fin] at h
  exact ⟨C, hC, fun f ε hε hs ↦ h f ε hε
    (fun t u ht ↦ congrArg f (funext fun i ↦ ht i (mem_univ i))) (fun i _ ↦ hs i)⟩

end SmoothDynamics.RankOne
