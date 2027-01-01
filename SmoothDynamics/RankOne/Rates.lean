/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Splitting
public import SmoothDynamics.RankOne.Growth
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the model growth law to uniform hyperbolicity

We allow a polynomial loss in the model growth along a ray, and different
powers above and below unit scale in the plaque estimate of Lemma 2.4.
This also handles the finitely many iterates for which the model norm has not
yet fallen below one.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SmoothDynamics.RankOne

/-- Absorb a polynomial loss into a slightly weaker exponential rate. -/
theorem exponential_bound_of_polynomial {m : ℕ → ℝ} {A r : ℝ} {d : ℕ}
    (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n, m n ≤ A * (1 + (n : ℝ)) ^ d * r ^ n) :
    ∃ M q : ℝ, 1 ≤ M ∧ 0 < q ∧ q < 1 ∧ ∀ n, m n ≤ M * q ^ n := by
  obtain ⟨q, hqr, hq⟩ := exists_between hr'
  have hq0 := hr.trans_lt hqr
  let u : ℕ → ℝ := fun n ↦ A * (1 + (n : ℝ)) ^ d * (r / q) ^ n
  have ht : Tendsto u atTop (𝓝 0) := polynomial_geometric_tendsto A d
    (div_nonneg hr hq0.le) ((div_lt_one hq0).mpr hqr)
  obtain ⟨B, hb⟩ := Metric.isBounded_range_iff.mp ht.cauchySeq.isBounded_range
  refine ⟨max 1 (B + u 0), q, le_max_left _ _, hq0, hq, fun n ↦ (h n).trans ?_⟩
  have hle : u n ≤ max 1 (B + u 0) := by
    refine le_trans ?_ (le_max_right 1 (B + u 0))
    rw [← sub_le_iff_le_add]
    exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using hb n 0)
  have he : A * (1 + (n : ℝ)) ^ d * r ^ n = u n * q ^ n := by
    dsimp only [u]
    rw [mul_assoc _ ((r / q) ^ n), ← mul_pow, div_mul_cancel₀ _ hq0.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg hq0.le n)

/-- Both branches of the derivative estimate give exponential decay along
a contracting ray. The exponent on the large branch need only be nonnegative. -/
theorem piecewise_rate {m : ℕ → ℝ} {A r θ p : ℝ} {d : ℕ}
    (hr : 0 ≤ r) (hr' : r < 1) (hm : ∀ n, 0 ≤ m n) (hθ : 0 < θ) (hp : 0 ≤ p)
    (h : ∀ n, m n ≤ A * (1 + (n : ℝ)) ^ d * r ^ n) :
    ∃ D t : ℝ, 0 ≤ D ∧ 0 < t ∧ t < 1 ∧
      ∀ n, (if m n ≤ 1 then m n ^ θ else m n ^ p) ≤ D * t ^ n := by
  obtain ⟨M, q, hM, hq, hq', H⟩ := exponential_bound_of_polynomial hr hr' h
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  refine ⟨M ^ p * M ^ θ, q ^ θ, by positivity, Real.rpow_pos_of_pos hq θ,
    Real.rpow_lt_one hq.le hq' hθ, ?_⟩
  intro n
  have hb : m n ≤ M := (H n).trans
    (mul_le_of_le_one_right hM0.le (pow_le_one₀ hq.le hq'.le))
  have ha : m n ^ θ ≤ M ^ θ * (q ^ θ) ^ n := by
    rw [Real.rpow_pow_comm hq.le θ n, ← Real.mul_rpow hM0.le (pow_nonneg hq.le n)]
    exact Real.rpow_le_rpow (hm n) (H n) hθ.le
  rw [mul_assoc]
  split
  · exact ha.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hM hp))
  · rename_i hn
    have hs : 1 ≤ M ^ θ * (q ^ θ) ^ n :=
      (Real.one_le_rpow (le_of_not_ge hn) hθ.le).trans ha
    exact (Real.rpow_le_rpow (hm n) hb hp).trans
      (le_mul_of_one_le_right (by positivity) hs)

variable {X : Type*} {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]

/-- A model ray together with the corresponding first derivative estimate on
one projected subbundle. The bound on the projection expresses uniformity of
the splitting in the background metric. -/
def ModelContraction (f : X → X) (A : ∀ n : ℕ, ∀ x, E x →L[ℝ] E (f^[n] x))
    (P : ∀ x, E x →L[ℝ] E x) : Prop :=
  ∃ (m : ℕ → ℝ) (d : ℕ) (B r θ p C K : ℝ),
    0 ≤ r ∧ r < 1 ∧ 0 < θ ∧ 0 ≤ p ∧ 0 ≤ C ∧ 0 ≤ K ∧
    (∀ n, 0 ≤ m n) ∧ (∀ n, m n ≤ B * (1 + (n : ℝ)) ^ d * r ^ n) ∧
    (∀ x v, ‖P x v‖ ≤ K * ‖v‖) ∧
    ∀ n x v, ‖A n x (P x v)‖ ≤
      C * (if m n ≤ 1 then m n ^ θ else m n ^ p) * ‖P x v‖

/-- A quantitative version of the transfer of a negative weight. -/
theorem ModelContraction.contracts {f : X → X}
    {A : ∀ n : ℕ, ∀ x, E x →L[ℝ] E (f^[n] x)} {P : ∀ x, E x →L[ℝ] E x}
    (h : ModelContraction f A P) : ContractsField f A P := by
  obtain ⟨m, d, B, r, θ, p, C, K, hr, hr', hθ, hp, hc, hk, hm, hb, hP, hA⟩ := h
  obtain ⟨D, t, hd, ht, ht', hrate⟩ := piecewise_rate hr hr' hm hθ hp hb
  refine ⟨C * D * K, t, by positivity, ht, ht', fun n x v ↦ (hA n x v).trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (hrate n) hc
  exact (mul_le_mul h₁ (hP x v) (norm_nonneg (P x v)) (by positivity)).trans_eq (by ring)

end SmoothDynamics.RankOne
