/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import ErgodicTheory.Ergodic.Birkhoff
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Maker's theorem with a moving cutoff

The length of the prefix divided by the time horizon may tend to any number in
the unit interval. Even at zero density, the prefix need not have bounded length.

The truncation argument follows the Maker step in Marcel Morgenstern's
`ErgodicTheory.Krieger.SMB.ChungMaker` (Apache 2.0). Here the summands are
arbitrary observables, the envelope is real-valued, and the estimate controls
all prefixes simultaneously.
-/

@[expose] public section

open MeasureTheory Filter ErgodicTheory
open scoped Topology

namespace SmoothDynamicsErgodic

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {k : ℕ → ℕ} {θ : ℝ}

omit [MeasurableSpace X] in
private theorem prefix_limit {f : X → ℝ} {x : X} {L : ℝ}
    (h : Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 L))
    (ht : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 θ)) :
    Tendsto (fun n => birkhoffSum T f (k n) x / (n : ℝ)) atTop (𝓝 (θ * L)) := by
  have he (n : ℕ) : birkhoffSum T f (k n) x / (n : ℝ) =
      ((k n : ℝ) / n) * birkhoffAverage ℝ T f (k n) x := by
    by_cases hk : k n = 0
    · simp [hk, birkhoffSum]
    · simp only [birkhoffAverage, smul_eq_mul]
      field_simp
  simp_rw [he]
  have ht0 : 0 ≤ θ := ge_of_tendsto ht (.of_forall fun n => by positivity)
  rcases ht0.eq_or_lt with heq | hpos
  · subst θ
    rw [zero_mul]
    obtain ⟨C, hC⟩ := h.norm.bddAbove_range
    apply ht.zero_mul_isBoundedUnder_le
    exact isBoundedUnder_of ⟨C, fun n => hC ⟨k n, rfl⟩⟩
  · have hkinf : Tendsto k atTop atTop := by
      apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
      refine (ht.pos_mul_atTop hpos tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'
    exact ht.mul (h.comp hkinf)

omit [MeasurableSpace X] in
private theorem truncated_prefix_limit {f : X → ℝ} {x : X} {L : ℝ}
    (h : Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 L)) (m : ℕ) :
    Tendsto (fun n => birkhoffSum T f (n - m) x / (n : ℝ)) atTop (𝓝 L) := by
  have hratio : Tendsto (fun n : ℕ => ((n - m : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (m : ℝ)
    have ht := hl.const_sub 1
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hn hn'
    rw [Nat.cast_sub hn, sub_div, div_self (Nat.cast_pos.mpr hn').ne']
  simpa only [one_mul] using prefix_limit h hratio

omit [IsProbabilityMeasure μ] in
private theorem envelopes {H : ℕ → X → ℝ} {D : X → ℝ}
    (hm : ∀ n, AEMeasurable (H n) μ) (hi : Integrable D μ)
    (hb : ∀ᵐ x ∂μ, ∀ n, ‖H n x‖ ≤ D x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 0)) :
    ∃ R : ℕ → X → ℝ, (∀ m, Integrable (R m) μ) ∧
      (∀ᵐ x ∂μ, ∀ m n, m ≤ n → ‖H n x‖ ≤ R m x) ∧
      Tendsto (fun m => ∫ x, R m x ∂μ) atTop (𝓝 0) := by
  let R (m : ℕ) (x : X) := ⨆ i : ℕ, ‖H (m+i) x‖
  have hmR (m : ℕ) : AEStronglyMeasurable (R m) μ :=
    (AEMeasurable.iSup fun i => (hm (m+i)).norm).aestronglyMeasurable
  have hR : ∀ᵐ x ∂μ, ∀ m n, m ≤ n → ‖H n x‖ ≤ R m x := by
    filter_upwards [hb] with x hx m n hmn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact le_ciSup (f := fun j => ‖H (m+j) x‖)
      ⟨D x, by rintro _ ⟨j, rfl⟩; exact hx (m+j)⟩ i
  have hD (m : ℕ) : ∀ᵐ x ∂μ, ‖R m x‖ ≤ D x := by
    filter_upwards [hb, hR] with x hx hr
    rw [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (hr m m le_rfl))]
    exact ciSup_le fun i => hx (m+i)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun m => R m x) atTop (𝓝 0) := by
    filter_upwards [hl, hR] with x hx hr
    apply tendsto_order.mpr
    constructor
    · intro c hc
      exact .of_forall fun m => hc.trans_le ((norm_nonneg _).trans (hr m m le_rfl))
    · intro c hc
      obtain ⟨b, hb, hbc⟩ := exists_between hc
      have hn := hx.norm
      rw [norm_zero] at hn
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hn.eventually_lt_const hb)
      filter_upwards [eventually_ge_atTop N] with m hm
      exact lt_of_le_of_lt (ciSup_le fun i => (hN (m+i) (by omega)).le) hbc
  refine ⟨R, fun m => hi.mono' (hmR m) (hD m), hR, ?_⟩
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    D hmR hi hD hlim

omit [MeasurableSpace X] in
private theorem prefix_error_bound {x : X} {H : ℕ → X → ℝ} {D R : X → ℝ} {m n l : ℕ}
    (hl : l ≤ n) (hb : ∀ j i : ℕ, ‖H i (T^[j] x)‖ ≤ D (T^[j] x))
    (hr : ∀ j i : ℕ, m ≤ i → ‖H i (T^[j] x)‖ ≤ R (T^[j] x)) :
    ‖∑ j ∈ Finset.range l, H (n - j) (T^[j] x)‖ ≤
      birkhoffSum T R n x + (birkhoffSum T D n x - birkhoffSum T D (n-m) x) := by
  have ht : birkhoffSum T D n x - birkhoffSum T D (n-m) x =
      ∑ j ∈ Finset.Ico (n-m) n, D (T^[j] x) := by
    rw [sub_eq_iff_eq_add, add_comm, birkhoffSum, birkhoffSum]
    exact (Finset.sum_range_add_sum_Ico _ (Nat.sub_le n m)).symm
  rw [ht]
  calc
    _ ≤ ∑ j ∈ Finset.range l, ‖H (n-j) (T^[j] x)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, ‖H (n-j) (T^[j] x)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) fun _ _ _ => norm_nonneg _
    _ ≤ _ := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le n m)]
      apply add_le_add
      · refine le_trans (b := ∑ j ∈ Finset.range (n-m), R (T^[j] x)) ?_ ?_
        · apply Finset.sum_le_sum
          intro j hj
          exact hr j _ (by have := Finset.mem_range.mp hj; omega)
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n m))
            fun j _ _ => (norm_nonneg _).trans (hr j m le_rfl)
      · exact Finset.sum_le_sum fun j _ => hb j _

private theorem prefix_error (hT : Ergodic T μ) {H : ℕ → X → ℝ} {D : X → ℝ}
    (hm : ∀ n, AEMeasurable (H n) μ) (hi : Integrable D μ)
    (hb : ∀ᵐ x ∂μ, ∀ n, ‖H n x‖ ≤ D x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 0)) (hk : ∀ n, k n ≤ n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (∑ j ∈ Finset.range (k n), H (n - j) (T^[j] x)) / (n : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨R, hIR, hR, hLI⟩ := envelopes hm hi hb hl
  have hoo : ∀ᵐ x ∂μ, ∀ j : ℕ, (∀ n, ‖H n (T^[j] x)‖ ≤ D (T^[j] x)) ∧
      (∀ m n, m ≤ n → ‖H n (T^[j] x)‖ ≤ R m (T^[j] x)) :=
    ae_all_iff.mpr fun j =>
      (hT.toMeasurePreserving.iterate j).quasiMeasurePreserving.tendsto_ae (hb.and hR)
  filter_upwards [hoo, tendsto_birkhoffAverage_ae_integral hT hi,
    ae_all_iff.mpr fun m => tendsto_birkhoffAverage_ae_integral hT (hIR m)] with x ho hD hB
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := (hLI.eventually_lt_const hε).exists
  have ht := (hB m).add (hD.sub (truncated_prefix_limit hD m))
  rw [sub_self, add_zero] at ht
  filter_upwards [ht.eventually_lt_const hm] with n hn
  rw [dist_zero_right, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hbound := prefix_error_bound (hk n) (fun j => (ho j).1) (fun j => (ho j).2 m)
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hbound (Nat.cast_nonneg n)) ?_
  rw [add_div, sub_div]
  simpa only [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul] using hn

/-- Maker's ergodic theorem for a prefix of length `k n ≤ n`, with time horizon `n`.
The observable at time `j` sees the remaining horizon `n - j`. -/
theorem moving_maker (hT : Ergodic T μ) {F : ℕ → X → ℝ} {f g : X → ℝ}
    (hF : ∀ n, Measurable (F n)) (hf : Integrable f μ) (hg : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, ∀ n, |F n x| ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hk : ∀ n, k n ≤ n) (ht : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 θ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (∑ j ∈ Finset.range (k n), F (n - j) (T^[j] x)) / (n : ℝ))
      atTop (𝓝 (θ * ∫ y, f y ∂μ)) := by
  have herror := prefix_error hT (H := fun n x => F n x - f x)
    (fun n => (hF n).aemeasurable.sub hf.aemeasurable) (hg.add hf.norm)
    (by
      filter_upwards [hb] with x hx n
      apply le_trans (norm_sub_le _ _)
      rw [Real.norm_eq_abs]
      exact add_le_add_left (hx n) _)
    (by
      filter_upwards [hlim] with x hx
      simpa only [sub_self] using hx.sub_const (f x)) hk
  filter_upwards [herror, tendsto_birkhoffAverage_ae_integral hT hf] with x he hx
  have h := he.add (prefix_limit hx ht)
  simpa only [Finset.sum_sub_distrib, sub_div, birkhoffSum, sub_add_cancel, zero_add] using h

end SmoothDynamicsErgodic
