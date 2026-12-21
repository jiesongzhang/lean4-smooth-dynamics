/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Tactic.Linarith

/-!
# Boundary clearance along orbits

For a partition, `b x` can be any lower bound on the radius of a ball about `x`
contained in its atom. Summability of the measures of the boundary layers gives
a positive orbit-dependent multiple of the prescribed radii, valid at *all* times.
Measure preservation is used only through outer measure inequalities.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace SmoothDynamics.BoundaryClearance

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {b : X → ℝ}

/-- A summable family of boundary layers controls the entire orbit. Summability
also implies positivity of `b` almost everywhere, including at every fixed iterate. -/
theorem ae_clearance_of_summable {r : ℕ → ℝ} (hT : MeasurePreserving T μ μ)
    (hr : ∀ n, 0 < r n) (hsum : (∑' n : ℕ, μ {x | b x ≤ r n}) ≠ ∞) :
    ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ * r n ≤ b (T^[n] x) := by
  have hpos : ∀ᵐ x ∂μ, 0 < b x := by
    filter_upwards [ae_eventually_notMem hsum] with x hx
    obtain ⟨n, hn⟩ := hx.exists
    exact (hr n).trans (lt_of_not_ge hn)
  have hiter : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < b (T^[n] x) :=
    ae_all_iff.mpr fun n => (hT.iterate n).quasiMeasurePreserving.ae hpos
  have hsum' : (∑' n : ℕ, μ {x | b (T^[n] x) ≤ r n}) ≠ ∞ :=
    ne_top_of_le_ne_top hsum (tsum_le_tsum fun n =>
      (hT.iterate n).measure_preimage_le {x | b x ≤ r n})
  filter_upwards [hiter, ae_eventually_notMem hsum'] with x hx htail
  obtain ⟨N, hN⟩ := htail.exists_forall_of_atTop
  obtain ⟨k, _, hk⟩ := (Finset.range (N + 1)).exists_min_image
    (fun n => b (T^[n] x) / r n) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  refine ⟨min 1 (b (T^[k] x) / r k), lt_min zero_lt_one (div_pos (hx k) (hr k)), fun n => ?_⟩
  rcases le_total n N with hn | hn
  · exact (le_div_iff₀ (hr n)).mp ((min_le_right _ _).trans
      (hk n (Finset.mem_range_succ_iff.mpr hn)))
  · exact (mul_le_of_le_one_left (hr n).le (min_le_left _ _)).trans (lt_of_not_ge (hN n hn)).le

/-- A linear upper bound for the measure of the thin layers gives geometric
clearance at any prescribed rate between zero and one. -/
theorem ae_geometric_clearance {ρ C : ℝ} (hT : MeasurePreserving T μ μ)
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hthin : ∀ t : ℝ, 0 < t → t ≤ 1 → μ {x | b x ≤ t} ≤ ENNReal.ofReal (C * t)) :
    ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ * ρ ^ n ≤ b (T^[n] x) := by
  refine ae_clearance_of_summable hT (r := fun n => ρ ^ n) (fun n => pow_pos hρ n) ?_
  exact ne_top_of_le_ne_top
    ((summable_geometric_of_lt_one hρ.le hρ').mul_left C).tsum_ofReal_ne_top
    (tsum_le_tsum fun n => hthin _ (pow_pos hρ n) (pow_le_one₀ hρ.le hρ'.le))

/-- For any finite measure, almost every cut of a real observable has summable
boundary layers along any given summable sequence of widths. In the special case
`f x = dist x z`, this selects radii of balls without assuming a density for `μ`. -/
theorem ae_summable_layers (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) {r : ℕ → ℝ} (hr : Summable r) :
    ∀ᵐ t : ℝ ∂volume, (∑' n, μ {x | |f x - t| ≤ r n}) ≠ ∞ := by
  let s (n : ℕ) := {p : ℝ × X | |f p.2 - p.1| ≤ r n}
  have hs : ∀ n, MeasurableSet (s n) := fun n =>
    measurableSet_le (continuous_abs.measurable.comp
      ((hf.comp measurable_snd).sub measurable_fst)) measurable_const
  let g (n : ℕ) (t : ℝ) := μ (Prod.mk t ⁻¹' s n)
  have hg : ∀ n, Measurable (g n) := fun n => measurable_measure_prodMk_left (hs n)
  have hvol (n : ℕ) : ∫⁻ t, g n t = ENNReal.ofReal (2 * r n) * μ Set.univ := by
    unfold g
    rw [← Measure.prod_apply (hs n), Measure.prod_apply_symm (hs n), ← lintegral_const]
    refine lintegral_congr (fun x => ?_)
    have heq : (fun t => (t, x)) ⁻¹' s n = Set.Icc (f x - r n) (f x + r n) := by
      ext t
      exact Set.mem_Icc_iff_abs_le (x := f x) (y := t) (z := r n)
    rw [heq, Real.volume_Icc, add_sub_sub_cancel, two_mul]
  have hsum : (∫⁻ t, ∑' n, g n t) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hg n).aemeasurable)]
    simp_rw [hvol]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (hr.mul_left 2).tsum_ofReal_ne_top (measure_ne_top μ _)
  exact (ae_lt_top (Measurable.tsum hg) hsum).mono (fun _ ht => ht.ne)

private theorem same_side {a b t : ℝ} (h : |a - b| < |a - t|) : a < t ↔ b < t := by
  constructor
  · intro ha
    rw [abs_of_neg (sub_neg.mpr ha)] at h
    linarith [(abs_lt.mp h).1]
  · intro hb
    by_contra! ha
    rw [abs_of_nonneg (sub_nonneg.mpr ha)] at h
    linarith [(abs_lt.mp h).2]

/-- A compact system admits arbitrarily fine finite measurable labels stable
on balls along almost every orbit. The alphabet records membership in a finite
family of open balls with a common radius. -/
theorem exists_fine_label [PseudoMetricSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {ε : ℝ} (hε : 0 < ε)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hsum : Summable r) :
    ∃ k : ℕ, ∃ a : X → Fin k → Bool, Measurable a ∧
      (∀ x y, a x = a y → dist x y < ε) ∧
      ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (y : X),
        dist (T^[n] x) y < δ * r n → a (T^[n] x) = a y := by
  classical
  obtain ⟨s, _, hs, hcover⟩ := finite_cover_balls_of_compact
    (X := X) isCompact_univ (show 0 < ε / 4 by linarith)
  let := hs.fintype
  let k := Fintype.card s
  let e : s ≃ Fin k := Fintype.equivFin s
  let z (i : Fin k) : X := e.symm i
  have hnet (x : X) : ∃ i, dist x (z i) < ε / 4 := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
    refine ⟨e ⟨y, hy⟩, ?_⟩
    simpa only [z, Equiv.symm_apply_apply] using Metric.mem_ball.mp hxy
  have hfull : ∀ᵐ t : ℝ ∂volume, ∀ i, (∑' n, μ {x | |dist x (z i) - t| ≤ r n}) ≠ ∞ :=
    ae_all_iff.mpr fun i => ae_summable_layers μ
      (continuous_id.dist (continuous_const (y := z i))).measurable hsum
  have hvol : volume (Set.Ioo (ε / 4) (ε / 2)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨t, ht, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae hfull)
  let a (x : X) (i : Fin k) := decide (dist x (z i) < t)
  refine ⟨k, a, measurable_pi_iff.mpr fun i => measurable_to_bool ?_, ?_, ?_⟩
  · simpa only [a, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, id_eq] using
      (isOpen_lt (continuous_id.dist (continuous_const (y := z i)))
        (continuous_const (y := t))).measurableSet
  · intro x y hxy
    obtain ⟨i, hi⟩ := hnet x
    have hx : a x i = true := decide_eq_true (hi.trans ht.1)
    rw [hxy] at hx
    have hy : dist y (z i) < t := of_decide_eq_true hx
    exact (dist_triangle_right x y (z i)).trans_lt (by linarith [ht.2])
  · have hc : ∀ᵐ x ∂μ, ∀ i, ∃ δ : ℝ, 0 < δ ∧
        ∀ n, δ * r n ≤ |dist (T^[n] x) (z i) - t| := ae_all_iff.mpr fun i =>
      ae_clearance_of_summable (b := fun y => |dist y (z i) - t|) hT hr (hgood i)
    filter_upwards [hc] with x hx
    choose δ hδ hbound using hx
    obtain ⟨j, _⟩ := hnet x
    obtain ⟨l, _, hl⟩ := Finset.univ.exists_min_image δ ⟨j, Finset.mem_univ _⟩
    refine ⟨δ l, hδ l, fun n y hy => funext fun i => ?_⟩
    have hlt := (abs_dist_sub_le (T^[n] x) y (z i)).trans_lt
      (hy.trans_le ((mul_le_mul_of_nonneg_right (hl i (Finset.mem_univ _)) (hr n).le).trans
        (hbound i n)))
    simp only [a, same_side hlt]

end SmoothDynamics.BoundaryClearance
