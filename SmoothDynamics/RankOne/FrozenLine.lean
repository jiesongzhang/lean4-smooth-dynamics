/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ControlledPatch
public import SmoothDynamics.RankOne.CurveFrame
public import SmoothDynamics.RankOne.PolynomialArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A polynomial model on a frozen line

We correct the polynomial on the line by two polynomials along an
arc. One approximates the observed function on that arc. The other
is the old model composed with a polynomial approximation of the arc.
This keeps the constants independent of the higher derivatives of the
old model, even as its scale shrinks.
-/

@[expose] public section

open Metric Set Polynomial
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform Taylor estimates to a prescribed real order. -/
theorem UniformlySmooth.polynomial_arcs {ι : Type*} {γ : ι → ℝ → E}
    (h : UniformlySmooth γ) (s : ℝ) :
    ∃ (R A : ℝ) (m : ℕ), 0 < R ∧ 0 < A ∧ ∀ i, ∀ r ∈ Ioo (0 : ℝ) R,
      ∃ g, PolynomialArc m g ∧ ∀ t : ℝ, |t| ≤ r → ‖γ i t - g t‖ ≤ A * r ^ s := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  obtain ⟨R, hR, hs, hb⟩ := h
  obtain ⟨M, hM, hM'⟩ := hb (n + 1)
  refine ⟨min R 1, M * 2 ^ (n + 1), n + 1, by positivity, by positivity, ?_⟩
  intro i r hr
  obtain ⟨hrR, hr1⟩ := lt_min_iff.mp hr.2
  obtain ⟨g, hg, he⟩ := arc_approximation hr.1 hrR hM.le (hs i) (hM' i)
  refine ⟨g, hg, fun t ht ↦ (he t ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr1.le (by push_cast; linarith)

private theorem corrected_error {u v a b c e A B D : ℝ}
    (h : |(u - a) - (v - b)| ≤ A) (h' : |b - c| ≤ B) (h'' : |v - e| ≤ D) :
    |u - (e - c + a)| ≤ A + B + D := by
  rw [abs_le] at h h' h'' ⊢
  constructor <;> linarith only [h.1, h.2, h'.1, h'.2, h''.1, h''.2]

/-- The three errors are a remainder increment, a model increment,
and a one-dimensional Taylor error. -/
theorem ControlledPatch.on_line {f p : E → ℝ} {x : E}
    {ρ L B : ℝ} {N : ℕ} (hp : PatchPolynomial N p) (h : ControlledPatch f p x ρ L B)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (y v : E) {γ g : ℝ → E} {m n : ℕ} (hg : PolynomialArc m g)
    {q : ℝ[X]} (hq : q.natDegree ≤ n) {r D A J : ℝ}
    (hs : ∀ t : ℝ, |t| ≤ r →
      y + t • v ∈ ball x ρ ∧ γ t ∈ ball x ρ ∧ g t ∈ ball x ρ ∧
        ‖γ t - (y + t • v)‖ ≤ D ∧ ‖γ t - g t‖ ≤ A ∧ |f (γ t) - q.eval t| ≤ J) :
    ∃ u : ℝ[X], u.natDegree ≤ max (max n (m * (N * m))) N ∧
      ∀ t : ℝ, |t| ≤ r → |f (y + t • v) - u.eval t| ≤ L * D + B * A + J := by
  obtain ⟨c, hc, hc'⟩ := hp.on_arc hg
  obtain ⟨a, ha, ha'⟩ := hp.line y v
  refine ⟨q - c + a, (natDegree_add_le _ _).trans
    (max_le_max ((natDegree_sub_le _ _).trans (max_le_max hq hc)) ha), fun t ht ↦ ?_⟩
  obtain ⟨hl, hγ, hg', hD, hA, hq'⟩ := hs t ht
  rw [eval_add, eval_sub, ← hc', ← ha']
  refine corrected_error (b := p (γ t)) ?_ ?_ hq'
  · rw [norm_sub_rev] at hD
    exact (h.remainder _ hl _ hγ).trans (mul_le_mul_of_nonneg_left hD hL)
  · exact (h.model _ hγ _ hg').trans (mul_le_mul_of_nonneg_left hA hB)

/-- The gain in approximation order is exactly the Hölder exponent. -/
theorem correction_scale {Q r : ℝ} (hQ : 0 ≤ Q) (hr : 0 < r)
    (s η L D A B : ℝ) :
    L * (Q * r) ^ (s - 1) * (D * r ^ (1 + η)) + L * (A * r ^ (s + η)) + B * r ^ (s + η) =
      (L * Q ^ (s - 1) * D + L * A + B) * r ^ (s + η) := by
  rw [Real.mul_rpow hQ hr.le]
  have he : r ^ (s - 1) * r ^ (1 + η) = r ^ (s + η) := by
    rw [← Real.rpow_add hr, show s - 1 + (1 + η) = s + η by ring]
  rw [← he]
  ring

end SmoothDynamics.RankOne
