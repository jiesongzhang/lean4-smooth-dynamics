/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.TranslationModes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A continuous transfer with a one-frequency defect

The amplitudes evolve by a linear map while the phases are pulled back
by the inverse of the base action. Their series gives a continuous
solution of the twisted equation in Section 6. A lift to a vector space
tests smoothness. Only the data of the lifted frequencies (growth and
nonproportionality), the amplitude estimates and periodicity enter the
test. Translation differences replace Fourier integration.
-/

@[expose] public section

open Filter Function Real
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The index starts at zero for amplitudes and one for phases. -/
noncomputable def transferSeries (v : ℕ → V) (φ : ℕ → Y → ℝ) (y : Y) : V :=
  ∑' n : ℕ, φ (n + 1) y • v n

namespace transferSeries

variable {v : ℕ → V} {φ : ℕ → Y → ℝ} {L : V →L[ℝ] V}

omit [NormedSpace ℝ V] in
/-- The summability condition holds on any exponentially contracting orbit. -/
theorem summable_of_geometric {C q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (h : ∀ n : ℕ, ‖v n‖ ≤ C * q ^ n) : Summable (fun n => ‖v n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h
    ((summable_geometric_of_lt_one hq hq₁).mul_left C)

private theorem term_le (hφ : ∀ i y, |φ i y| ≤ 1) (n : ℕ) (y : Y) :
    ‖φ (n + 1) y • v n‖ ≤ ‖v n‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hφ _ _)

variable [CompleteSpace V]

theorem continuous [TopologicalSpace Y] (hs : Summable fun n => ‖v n‖)
    (hc : ∀ n, Continuous (φ n)) (hφ : ∀ n y, |φ n y| ≤ 1) :
    Continuous (transferSeries v φ) :=
  continuous_tsum (f := fun n y => φ (n + 1) y • v n)
    (fun n => (hc (n + 1)).smul continuous_const) hs (term_le hφ)

/-- The twisted defect telescopes to the first phase alone. -/
theorem equation {B : Y → Y} (hs : Summable fun n => ‖v n‖)
    (hv : ∀ n, v (n + 1) = L (v n))
    (hφ : ∀ n y, |φ n y| ≤ 1) (hB : ∀ n y, φ (n + 1) (B y) = φ n y) (y : Y) :
    transferSeries v φ (B y) - L (transferSeries v φ y) = φ 0 y • v 0 := by
  have ha (z : Y) : Summable (fun n => φ (n + 1) z • v n) :=
    Summable.of_norm_bounded hs (fun n => term_le hφ n z)
  unfold transferSeries
  rw [(ha (B y)).tsum_eq_zero_add, L.map_tsum (ha y), hB]
  have he (n : ℕ) : φ (n + 1 + 1) (B y) • v (n + 1) = L (φ (n + 1) y • v n) := by
    rw [hB, hv, map_smul]
  simp_rw [he]
  exact add_sub_cancel_right _ _

omit [CompleteSpace V] in
/-- Invertibility of the linear map bounds the speed of decay from below. -/
theorem amplitude (R : V →L[ℝ] V) (hR : LeftInverse R L) (hv : ∀ n, v (n + 1) = L (v n))
    (n : ℕ) : ‖v 0‖ ≤ ‖R‖ ^ n * ‖v n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := R.le_opNorm (v (n + 1))
    rw [hv, hR _] at h
    rw [pow_succ, mul_assoc, hv]
    exact ih.trans (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) n))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem half_period (ξ : E →L[ℝ] ℝ) (hξ : 0 < ‖ξ‖) :
    ∃ a : E, ξ a = π ∧ ‖a‖ * ‖ξ‖ ≤ 2 * π := by
  obtain ⟨w, hw, h⟩ := ξ.exists_lt_apply_of_lt_opNorm (half_lt_self hξ)
  have hpos : 0 < ‖ξ w‖ := (half_pos hξ).trans h
  refine ⟨(π / ξ w) • w, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hpos)]
  · rw [norm_smul, norm_div, Real.norm_of_nonneg pi_pos.le]
    calc
      _ ≤ π / ‖ξ w‖ * 1 * (2 * ‖ξ w‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw.le (by positivity)) (by linarith only [h])
          (norm_nonneg _) (by positivity)
      _ = 2 * π := by rw [mul_one, mul_left_comm, div_mul_cancel₀ _ hpos.ne']

omit [CompleteSpace V] in
private theorem separated_sines {ξ : ℕ → E →L[ℝ] ℝ}
    (h : ∀ i j, j ≠ i → ∃ b, ξ i b = 0 ∧ ξ j b ≠ 0) (i : ℕ) :
    SeparatesMode (fun j x => Real.sin (ξ j x) • v j) i := by
  intro j hj
  obtain ⟨b, hb, hb'⟩ := h i j hj
  refine ⟨(π / ξ j b) • b, ?_, ?_⟩
  · intro x
    dsimp only
    rw [map_add, map_smul, hb, smul_zero, add_zero]
  · intro x
    dsimp only
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hb', Real.sin_add_pi, neg_smul]

/-- A periodic lift with exponentially growing, pairwise nonproportional
sine frequencies is not smooth. The coefficient map `L` need not be
diagonalizable or globally contracting. -/
theorem not_smooth_lift {ξ : ℕ → E →L[ℝ] ℝ} {p : E → Y}
    (hs : Summable fun n => ‖v n‖) (hv₀ : v 0 ≠ 0)
    (hv : ∀ n, v (n + 1) = L (v n)) (R : V →L[ℝ] V) (hR : LeftInverse R L)
    (hφ : ∀ i x, φ (i + 1) (p x) = Real.sin (ξ i x))
    (hsep : ∀ i j, j ≠ i → ∃ b, ξ i b = 0 ∧ ξ j b ≠ 0)
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hg : ∀ i : ℕ, 1 ≤ C * δ ^ i * ‖ξ i‖)
    {s : Set E} (hcompact : IsCompact s)
    (hper : ∀ x, ∃ a : E, x + a ∈ s ∧ ∀ i y, φ (i + 1) (p (y + a)) = φ (i + 1) (p y)) :
    ¬ContDiff ℝ ∞ (transferSeries v φ ∘ p) := by
  let u : ℕ → E → V := fun i x => Real.sin (ξ i x) • v i
  have hl : TendstoUniformly (fun t : Finset ℕ => fun x => ∑ i ∈ t, u i x)
      (transferSeries v φ ∘ p) atTop := by
    simp only [comp_def, transferSeries, hφ]
    refine tendstoUniformly_tsum (f := u) hs ?_
    intro n x
    unfold u
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have ha (i : ℕ) : ∃ a, ξ i a = π ∧ ‖a‖ * ‖ξ i‖ ≤ 2 * π := by
    apply half_period
    exact pos_of_mul_pos_right (zero_lt_one.trans_le (hg i)) (by positivity)
  refine not_contDiff_of_small_flips (separated_sines hsep) hl hcompact ?_
    (C := 2 * π * C) hδ.le hδ₁ (norm_pos_iff.mpr hv₀) (norm_nonneg R) ?_ ?_
  · intro x
    obtain ⟨a, hx, h⟩ := hper x
    refine ⟨a, hx, fun y => ?_⟩
    simp only [comp_apply, transferSeries]
    exact tsum_congr fun n => by rw [h n y]
  · intro i
    obtain ⟨a, he, hd⟩ := ha i
    refine ⟨a, ?_, ?_⟩
    · calc
        ‖a‖ ≤ ‖a‖ * (C * δ ^ i * ‖ξ i‖) := le_mul_of_one_le_right (norm_nonneg _) (hg i)
        _ = ‖a‖ * ‖ξ i‖ * (C * δ ^ i) := by ring
        _ ≤ 2 * π * (C * δ ^ i) := mul_le_mul_of_nonneg_right hd (by positivity)
        _ = _ := by ring
    · intro x
      rw [map_add, he, Real.sin_add_pi, neg_smul]
  · intro i
    obtain ⟨a, he, _⟩ := ha i
    refine ⟨(2 : ℝ)⁻¹ • a, ?_⟩
    rw [map_smul, smul_eq_mul, he, inv_mul_eq_div, Real.sin_pi_div_two, one_smul]
    exact amplitude R hR hv i

end transferSeries

end SmoothDynamics.RankOne
