/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PeriodicJet
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Changes of coordinates for periodic jets

Equation (2.1) follows from a finite Taylor identity for the change of
coordinates. A flat remainder decays geometrically along every orbit once
the orbit enters a contracting chart. The time of entry affects the
constant and leaves the decay rate unchanged.
-/

@[expose] public section

open Filter Function Metric Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

/-- Absorb a finite initial segment into the constant in a geometric bound. -/
theorem geometric_bound_of_tail {u : ℕ → ℝ} {r C : ℝ} {N : ℕ} (hr : 0 < r)
    (h : ∀ n, u (N + n) ≤ C * r ^ n) :
    ∃ D : ℝ, ∀ n, u n ≤ D * r ^ n := by
  let B := fun n => |u n| / r ^ n
  let D := |C| / r ^ N + ∑ n ∈ Finset.range N, B n
  have hB (n : ℕ) : 0 ≤ B n := div_nonneg (abs_nonneg _) (pow_nonneg hr.le _)
  refine ⟨D, ?_⟩
  intro n
  rcases lt_or_ge n N with hn | hn
  · have hb : B n ≤ D := (Finset.single_le_sum (f := B) (fun j _ => hB j)
      (Finset.mem_range.mpr hn)).trans (le_add_of_nonneg_left
        (div_nonneg (abs_nonneg _) (pow_nonneg hr.le _)))
    exact (le_abs_self _).trans ((div_le_iff₀ (pow_pos hr n)).mp hb)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hD : |C| / r ^ N ≤ D :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hB j)
    have hC : C ≤ D * r ^ N := (le_abs_self _).trans ((div_le_iff₀ (pow_pos hr N)).mp hD)
    rw [pow_add, ← mul_assoc]
    exact (h m).trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hr.le _))

universe uE

variable {E W : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E → E} {c : ℝ} {d : ℕ}

/-- A flat germ provides the orbitwise error bound for the change of charts. -/
theorem flat_along_returns (hf : ContDiff ℝ ∞ f) (hfix : f 0 = 0)
    (hconv : ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 0))
    (hf0 : ‖fderiv ℝ f 0‖ < c) (hc : c ≤ 1)
    {R : E → W} (hR : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ R x)
    (hflat : ∀ j < d, iteratedFDeriv ℝ j R 0 = 0) (x : E) :
    ∃ D : ℝ, ∀ n, ‖R (f^[n] x)‖ ≤ D * (c ^ d) ^ n := by
  obtain ⟨r, q, hr, hq, hqc, hu, hder, hmap, _⟩ :=
    exists_contracting_chart hf hR hfix hf0 hc
  have h0 : (0 : E) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have hentry : ∀ᶠ n : ℕ in atTop, f^[n] x ∈ closedBall 0 r :=
    (hconv x).eventually (closedBall_mem_nhds _ hr)
  obtain ⟨N, hN⟩ := hentry.exists
  have hsm (y : E) (_ : y ∈ closedBall 0 r) : ContDiffAt ℝ ∞ f y := hf.contDiffAt
  obtain ⟨B, _, hb⟩ := iterate_derivative_bounds (isCompact_closedBall (0 : E) r)
    (convex_closedBall _ _) h0 hsm hmap hfix hq hqc hc hder
  obtain ⟨A, hA, ha⟩ := flat_derivative_bounds (isCompact_closedBall (0 : E) r)
    (convex_closedBall _ _) h0 hu hflat
  refine geometric_bound_of_tail (N := N) (C := A 0 * B 0 ^ d)
    (pow_pos (hq.trans_lt hqc) d) ?_
  intro n
  rw [Nat.add_comm N n, iterate_add_apply]
  have hnorm : ‖f^[n] (f^[N] x)‖ ≤ B 0 * c ^ n := by
    simpa only [norm_iteratedFDeriv_zero] using hb 0 n _ hN
  have hres : ‖R (f^[n] (f^[N] x))‖ ≤ A 0 * ‖f^[n] (f^[N] x)‖ ^ d := by
    simpa only [norm_iteratedFDeriv_zero, Nat.sub_zero] using ha 0 _ (hmap.iterate n hN)
  refine hres.trans ?_
  rw [mul_assoc, ← pow_mul, Nat.mul_comm d n, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm d) (hA 0)

/-- Compatibility with the return and agreement through jet order imply
the exact change-of-charts formula for the two limits. -/
theorem IsJetLimit.intertwines_of_finite_order {Y V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Y → Y} {T : V ≃L[ℝ] V} {A : W ≃L[ℝ] W} {u J : E → V} {v K : Y → W}
    (hJ : IsJetLimit f T u J) (hK : IsJetLimit g A v K)
    (k : E → Y) (L : V →L[ℝ] W) (hk : Semiconj k f g) (hL : Semiconj L T A)
    (hf : ContDiff ℝ ∞ f) (hfix : f 0 = 0)
    (hconv : ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 0))
    (hf0 : ‖fderiv ℝ f 0‖ < c) (hc : c ≤ 1)
    (hR : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ (v ∘ k - L ∘ u) x)
    (hflat : ∀ j < d, iteratedFDeriv ℝ j (v ∘ k - L ∘ u) 0 = 0)
    {C s : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s) (hgap : s * c ^ d < 1)
    (hinv : ∀ n w, ‖(A.symm : W → W)^[n] w‖ ≤ C * s ^ n * ‖w‖)
    (x : E) : K (k x) = L (J x) := by
  have hc0 := (norm_nonneg (fderiv ℝ f 0)).trans hf0.le
  exact hJ.intertwines hK k L hk hL hC hs (pow_nonneg hc0 d) hgap hinv
    (flat_along_returns hf hfix hconv hf0 hc hR hflat) x

end SmoothDynamics.RankOne
