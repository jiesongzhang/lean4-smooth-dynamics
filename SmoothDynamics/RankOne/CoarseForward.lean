/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.AnosovExpansive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential contraction of forward-close pairs

If two successive sampled chords violate contraction, the next chord
must at least double. Iteration contradicts compactness.
-/

@[expose] public section

open Bundle Filter Function Set Topology Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

theorem forward_decay {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {B : ℝ} (hb : ∀ k, a k ≤ B)
    (hd : ∀ k, 2 * a (k + 1) ≤ max (a (k + 2)) (a k)) (k : ℕ) :
    a k ≤ (1 / 2 : ℝ) ^ k * a 0 := by
  have step (i : ℕ) : 2 * a (i + 1) ≤ a i := by
    by_contra! hi
    have hp : 0 < a (i + 1) := by linarith only [ha i, hi]
    have h (j : ℕ) : ∃ l, 2 ^ j * a (i + 1) ≤ a (l + 1) ∧ a l < 2 * a (l + 1) := by
      induction j with
      | zero => exact ⟨i, by rw [pow_zero, one_mul], hi⟩
      | succ j ih =>
        obtain ⟨l, hl, hs⟩ := ih
        have hl' := (le_max_iff.mp (hd l)).resolve_right hs.not_ge
        refine ⟨l + 1, ?_, ?_⟩
        · rw [pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left hl zero_le_two).trans hl'
        · linarith only [hl', hs, ha l]
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B / a (i + 1)) one_lt_two
    obtain ⟨l, hl, _⟩ := h j
    exact (not_le_of_gt ((div_lt_iff₀ hp).mp hj)) (hl.trans (hb _))
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ]
    linarith only [step k, ih]

variable {M E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W} {g : M ≃ₘ⟮I, I⟯ M}

/-- All forward-close pairs contract in the observed distance at a
common sequence of sampling times. -/
theorem contracting_chords (hg : IsAnosov I g) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)) :
    ∃ (n : ℕ) (δ : ℝ), 0 < n ∧ 0 < δ ∧ ∀ x y,
      (∀ j : ℕ, dist (g.toEquiv^[j] x) (g.toEquiv^[j] y) < δ) →
      ∀ k : ℕ, dist (e (g.toEquiv^[n * k] x)) (e (g.toEquiv^[n * k] y)) ≤
        (1 / 2 : ℝ) ^ k * dist (e x) (e y) := by
  obtain ⟨n, δ, hn, hδ, hd⟩ := hg.chord_doubling he hi
  obtain ⟨C, hc⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuous.continuousOn
  let f := g.toEquiv
  let a := fun (k : ℕ) (x : M) ↦ f^[n * k] x
  have hs (k : ℕ) (x : M) : f^[n] (a k x) = a (k + 1) x := by
    simp only [a, Nat.mul_succ, Nat.add_comm (n * k), iterate_add_apply]
  have hb (k : ℕ) (x : M) : f.symm^[n] (a (k + 1) x) = a k x := by
    rw [← hs]
    exact f.leftInverse_symm.iterate n _
  refine ⟨n, δ, hn, hδ, fun x y h k ↦ ?_⟩
  let d := fun j ↦ dist (e (a j x)) (e (a j y))
  have hB (j) : d j ≤ C + C :=
    (dist_le_norm_add_norm _ _).trans (add_le_add (hc _ (mem_univ _)) (hc _ (mem_univ _)))
  have hs' (j) : 2 * d (j + 1) ≤ max (d (j + 2)) (d j) := by
    have t := hd (a (j + 1) x) (a (j + 1) y) (h _)
    change 2 * d (j + 1) ≤ max
      (dist (e (f^[n] (a (j + 1) x))) (e (f^[n] (a (j + 1) y))))
      (dist (e (f.symm^[n] (a (j + 1) x))) (e (f.symm^[n] (a (j + 1) y)))) at t
    rw [hs, hs, hb, hb] at t
    exact t
  simpa only [d, a, f, Nat.mul_zero, iterate_zero, id_eq] using
    forward_decay (a := d) (fun _ ↦ dist_nonneg) hB hs' k

end SmoothDynamics.RankOne.Coarse
