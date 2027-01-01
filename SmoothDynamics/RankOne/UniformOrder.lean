/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.PeriodicLeaf
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A common jet order for long returns

Take one family of bounds on the first derivative and its inverse.
All sufficiently long returns use the same Taylor order, even though
the spectral projection is allowed to depend on the return. In a
fixed model space this gives a common dimension bound.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

/-- A constant in front of a geometric estimate is absorbed by
arbitrarily small strict slack in the rate. -/
theorem eventual_geometric_lt (C : ℝ) {q r : ℝ} (hq : 0 ≤ q) (hr : q < r) :
    ∀ᶠ n : ℕ in atTop, C * q ^ n < r ^ n := by
  have hr₀ := hq.trans_lt hr
  have h : Tendsto (fun n : ℕ ↦ C * (q / r) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hq hr₀.le) ((div_lt_one hr₀).mpr hr)).const_mul C
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change C * (q / r) ^ n < 1 at hn
  rwa [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hr₀ n)] at hn

/-- Choose the first omitted degree before choosing the return. -/
theorem uniform_gap (C D : ℝ) {q c s : ℝ}
    (hq : 0 ≤ q) (hqc : q < c) (hc : c < 1) (hs : 0 ≤ s) :
    ∃ d : ℕ, 1 < d ∧ ∀ᶠ n : ℕ in atTop,
      C * q ^ n < c ^ n ∧ c ^ n < 1 ∧ D * s ^ n * (c ^ n) ^ d < 1 := by
  have hc₀ := hq.trans_lt hqc
  obtain ⟨d, hd, hgap⟩ := exists_cut_order s hc₀ hc
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventual_geometric_lt C hq hqc,
    eventual_geometric_lt 1 hc₀.le hc,
    eventual_geometric_lt D (mul_nonneg hs (pow_nonneg hc₀.le d)) hgap] with n hn h₁ h₂
  rw [one_mul, one_pow] at h₁
  rw [mul_pow, pow_right_comm c d n, ← mul_assoc, one_pow] at h₂
  exact ⟨hn, h₁, h₂⟩

/-- A single lower bound on the multiplier covers every positive period. -/
theorem cofinal_periods {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, 0 < p → P (m * p) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (0 : ℕ)))
  exact ⟨m, (hm m le_rfl).2, fun p hp ↦ (hm _ (Nat.le_mul_of_pos_right m hp)).1⟩

open ScalarJet

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 600000 in
-- The chosen jet order enters every complex column and spectral subspace below.
/-- A uniform version of the single-center construction. The same
multiplier works for every period. No uniform bound on higher derivatives
of the return or on the size of the local inverse is assumed. -/
theorem common_order_for_returns (C D : ℝ) {q c s : ℝ}
    (hq : 0 ≤ q) (hqc : q < c) (hc : c < 1) (hs : 0 ≤ s) :
    ∃ d m : ℕ, 1 < d ∧ 0 < m ∧ ∀ p : ℕ, 0 < p →
      ∀ (f : E ≃ₜ E) (G : E ≃L[ℝ] E),
        ContDiff ℝ ∞ f → ContDiff ℝ ∞ f.symm → f 0 = 0 →
        (∀ x, Tendsto (fun n ↦ f^[n] x) atTop (𝓝 0)) →
        HasFDerivAt f G.toContinuousLinearMap 0 →
        ‖G.toContinuousLinearMap‖ ≤ C * q ^ (m * p) →
        ‖G.symm.toContinuousLinearMap‖ ≤ D * s ^ (m * p) →
        ∃ (U : Submodule ℂ (ComplexColumn E d)) (A : U ≃L[ℝ] U) (u : E → U),
          Module.finrank ℂ U ≤ Module.finrank ℂ (ComplexColumn E d) ∧
          ReturnJet f A u d (c ^ (m * p)) ∧
          ∀ k : E ≃ₜ E, ContDiff ℝ ∞ k → ContDiff ℝ ∞ k.symm → k 0 = 0 →
            Semiconj k f f → ∃ S : U ≃L[ℝ] U, Semiconj S A A ∧
              ContDiff ℝ ∞ (u ∘ k - S ∘ u) ∧
              ∀ j < d, iteratedFDeriv ℝ j (u ∘ k - S ∘ u) 0 = 0 := by
  obtain ⟨d, hd, ht⟩ := uniform_gap C D hq hqc hc hs
  obtain ⟨m, hm, hp⟩ := cofinal_periods ht
  refine ⟨d, m, hd, hm, ?_⟩
  intro p hpos f G hf hi h0 ha hg h₁ h₂
  obtain ⟨hl, hu, hb⟩ := hp p hpos
  have hleft : ‖fderiv ℝ f 0‖ < c ^ (m * p) := by
    rw [hg.fderiv]
    exact h₁.trans_lt hl
  have hv := (gelfandRadius_le_norm G.symm.toContinuousLinearMap).trans h₂
  have hgap := (mul_le_mul_of_nonneg_right hv
    (pow_nonneg (pow_nonneg (hq.trans hqc.le) (m * p)) d)).trans_lt hb
  obtain ⟨U, A, u, h⟩ := exists_equivariant_return (f := f) (G := G)
    hf hi h0 ha hleft hu hg hd hgap
  exact ⟨U, A, u, Submodule.finrank_le U, h⟩

end SmoothDynamics.RankOne
