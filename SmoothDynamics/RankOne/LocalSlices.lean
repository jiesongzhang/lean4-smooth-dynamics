/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.DiagonalFourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localizing the two-copy identity

The cutoff is supported inside the coordinate neighborhood. We use
the product rule only on that open set. This permits arbitrary values
of the uncut functions outside the chart.
-/

@[expose] public section

open MeasureTheory Function Filter Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness only in the second variable, with bounds uniform in
the first one on the chosen coordinate neighborhood. -/
structure LocalSlices (a : E → E → F) (U : Set E) : Prop where
  continuous : ContinuousOn (uncurry a) (U ×ˢ U)
  smooth : ∀ x ∈ U, ContDiffOn ℝ ∞ (a x) U
  bounds : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ U, ∀ y ∈ U, ‖iteratedFDeriv ℝ n (a x) y‖ ≤ C

variable {φ : E → ℝ} {U : Set E}

/-- Cutoff in the two variables, with the same scalar factor in each. -/
def cutSlices (φ : E → ℝ) (a : E → E → F) (x y : E) : F :=
  φ x • (φ y • a x y)

private theorem continuous_cutoff {X : Type*} [TopologicalSpace X]
    {f : X → F} {s : Set X} {b : X → ℝ} (hs : IsOpen s)
    (hf : ContinuousOn f s) (h : Continuous b) (hb : tsupport b ⊆ s) :
    Continuous (fun x ↦ b x • f x) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ s
  · exact h.continuousAt.smul (hf.continuousAt (hs.mem_nhds hx))
  · apply (continuousAt_const (y := (0 : F))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hb x) hx)] with y hy
    simp only [hy, Pi.zero_apply, zero_smul]

variable {a : E → E → F}

omit [NormedSpace ℝ E] in
private theorem support_cutSlices (φ : E → ℝ) (x y : E)
    (hne : cutSlices φ a x y ≠ 0) : x ∈ tsupport φ ∧ y ∈ tsupport φ := by
  constructor
  · exact subset_tsupport φ (show φ x ≠ 0 from fun hz ↦ hne (by simp [cutSlices, hz]))
  · exact subset_tsupport φ (show φ y ≠ 0 from fun hz ↦ hne (by simp [cutSlices, hz]))

theorem LocalSlices.continuous_cut (ha : LocalSlices a U) (ho : IsOpen U)
    (hp : tsupport φ ⊆ U) (hc : Continuous φ) :
    Continuous (uncurry (cutSlices φ a)) := by
  have h : tsupport (fun z : E × E ↦ φ z.1 * φ z.2) ⊆ U ×ˢ U := by
    apply Subset.trans _ (prod_mono hp hp)
    refine closure_minimal ?_ (isClosed_tsupport φ |>.prod (isClosed_tsupport φ))
    intro z hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hh := continuous_cutoff (ho.prod ho) ha.continuous
    ((hc.comp continuous_fst).mul (hc.comp continuous_snd)) h
  change Continuous (fun z : E × E ↦ φ z.1 • (φ z.2 • a z.1 z.2))
  simpa only [Pi.mul_apply, comp_apply, mul_smul, uncurry] using hh

theorem LocalSlices.smooth_cut (ha : LocalSlices a U) (ho : IsOpen U)
    (hp : tsupport φ ⊆ U) (hc : ContDiff ℝ ∞ φ) (x : E) :
    ContDiff ℝ ∞ (cutSlices φ a x) := by
  by_cases hx : x ∈ U
  · refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
    by_cases hy : y ∈ U
    · exact contDiffAt_const.smul (hc.contDiffAt.smul
        ((ha.smooth x hx).contDiffAt (ho.mem_nhds hy)))
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hp y) hy)] with z hz
      simp [cutSlices, hz]
  · have hz := image_eq_zero_of_notMem_tsupport (mt (@hp x) hx)
    change ContDiff ℝ ∞ (fun y ↦ φ x • (φ y • a x y))
    simpa only [hz, zero_smul] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ (0 : F)))


/-- The product rule in the smooth variable preserves uniform bounds
after multiplication by cutoffs in both variables. -/
theorem LocalSlices.bounds_cut (ha : LocalSlices a U) (ho : IsOpen U)
    (hp : tsupport φ ⊆ U) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hm : ∀ x, ‖φ x‖ ≤ 1) (n : ℕ) :
    ∃ C : ℝ, ∀ x, ∀ y ∈ tsupport φ, ‖iteratedFDeriv ℝ n (cutSlices φ a x) y‖ ≤ C := by
  choose D hd using ha.bounds
  have hφ (i : ℕ) : ∃ M : ℝ, ∀ y ∈ tsupport φ, ‖iteratedFDeriv ℝ i φ y‖ ≤ M :=
    (show IsCompact (tsupport φ) from hk).exists_bound_of_continuousOn
      (hc.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  choose M hM using hφ
  let C := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M i * D (n - i)
  refine ⟨max C 0, fun x y hy ↦ ?_⟩
  by_cases hx : x ∈ U
  · have hy' := hp hy
    have hs : ContDiffAt ℝ ∞ (fun t ↦ φ t • a x t) y :=
      hc.contDiffAt.smul ((ha.smooth x hx).contDiffAt (ho.mem_nhds hy'))
    change ‖iteratedFDeriv ℝ n (φ x • (fun t ↦ φ t • a x t)) y‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (a := φ x) (i := n) (hs.of_le (by simp)), norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hm x)).trans (le_max_of_le_left ?_)
    have hh := norm_iteratedFDerivWithin_smul_le hc.contDiffOn (ha.smooth x hx)
      ho.uniqueDiffOn hy' (n := n) (by simp)
    rw [iteratedFDerivWithin_of_isOpen _ ho hy'] at hh
    refine hh.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [iteratedFDerivWithin_of_isOpen _ ho hy', iteratedFDerivWithin_of_isOpen _ ho hy']
    have hmi := hM i y hy
    exact mul_le_mul (mul_le_mul_of_nonneg_left hmi (by positivity))
      (hd _ x hx y hy') (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans hmi))
  · have hz := image_eq_zero_of_notMem_tsupport (mt (@hp x) hx)
    have he : cutSlices φ a x = 0 := by ext y; simp [cutSlices, hz]
    rw [he]
    simp


theorem LocalSlices.localize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} {U : Set E} {a : E → E → ℂ} (ha : LocalSlices a U)
    (ho : IsOpen U) (hp : tsupport φ ⊆ U) (hc : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hm : ∀ x, ‖φ x‖ ≤ 1) : FourierSlices (cutSlices φ a) (tsupport φ) :=
  ⟨hk, ha.continuous_cut ho hp hc.continuous, support_cutSlices φ, ha.smooth_cut ho hp hc,
    ha.bounds_cut ho hp hc hk hm⟩

section Local

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    [MeasurableSpace D] [BorelSpace D] {O : Set D}

/-- The diagonal argument is local. There is no need to assume a
compactly supported extension of the unknown function. -/
theorem smoothOn_of_two_copies {f : D → ℂ} {a b : D → D → ℂ} (ho : IsOpen O)
    (ha : LocalSlices a O) (hb : LocalSlices b O) (hc : ContinuousOn f O)
    (hid : ∀ x ∈ O, ∀ y ∈ O, f x * f y = a x y - b y x) :
    ContDiffOn ℝ ∞ f O := by
  intro z hz
  obtain ⟨φ, hp, hk, hs, hr, he⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hz)
  have hm (x) : ‖φ x‖ ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := hr (mem_range_self x)
    rwa [Real.norm_of_nonneg h₁]
  have H : ContDiff ℝ ∞ (fun x ↦ φ x • f x) := by
    refine smooth_of_two_copies (ha.localize ho hp hs hk hm) (hb.localize ho hp hs hk hm)
      (continuous_cutoff ho hc hs.continuous hp) ?_
    intro x y
    by_cases hx : x ∈ O
    · by_cases hy : y ∈ O
      · simp only [cutSlices, Complex.real_smul]
        linear_combination (↑(φ x) * ↑(φ y) : ℂ) * hid x hx y hy
      · simp [cutSlices, image_eq_zero_of_notMem_tsupport (mt (@hp y) hy)]
    · simp [cutSlices, image_eq_zero_of_notMem_tsupport (mt (@hp x) hx)]
  have hn : φ z ≠ 0 := he ▸ one_ne_zero
  apply ContDiffAt.contDiffWithinAt
  apply ((hs.contDiffAt.inv hn).smul H.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hs.continuous.continuousAt.eventually_ne hn] with x hx
  exact (inv_smul_smul₀ hx (f x)).symm

end Local

end SmoothDynamics.RankOne
