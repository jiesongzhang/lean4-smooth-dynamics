/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
import PesinBridge.WindowPacking

/-!
# Packing over an open part of the base

We localize the multiplicity argument of `SmoothDynamics.GraphPacking`.
The cover only needs to see graph points above the designated open set.
A single positive outer measure set of centers enforces both the local
volume estimate and containment of the relevant base balls. This allows
the oscillation to be specified only almost everywhere.
-/

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal NNReal MeasureTheory
open InvariantGraphs

namespace SmoothDynamics.GraphPacking
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {f : X → Y} {p : Y → X} {K : ℝ≥0} {r L : ℝ} {F : Finset Y} {U : Set X}

/-- Each radius-`r` ball of a graph cover can account for at most `2*r` of the
excursion, and only if its projected center is close enough. -/
private theorem local_multiplicity {x : X} (h : Excursion f x r L) (hr : 0 < r)
    (hf : Continuous f) (hp : LipschitzWith K p) (hs : ∀ x, p (f x) = x)
    (hxU : ball x r ⊆ U) (hc : ∀ y ∈ f '' U, ∃ z ∈ F, dist y z ≤ r) :
    L ≤ ∑ z ∈ F, (ball (p z) ((1 + K : ℝ) * r)).indicator (fun _ => 2 * r) x := by
  classical
  obtain ⟨D, hD, hx, hsub, y, hy, hL⟩ := h
  let I (z : Y) := closedBall (dist z (f x)) r
  let A (z : Y) := x ∈ ball (p z) ((1 + K : ℝ) * r)
  let G := F.filter A
  have hcov : Icc 0 L ⊆ ⋃ z ∈ G, I z := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := hD.intermediate_value hx hy
      (hf.dist continuous_const).continuousOn
      (show t ∈ Icc (dist (f x) (f x)) (dist (f y) (f x)) from
        ⟨by simpa using ht.1, ht.2.trans hL⟩)
    obtain ⟨z, hz, hwz⟩ := hc (f w) ⟨w, hxU (hsub hw), rfl⟩
    have hA : A z := by
      apply mem_ball.mpr
      calc
        dist x (p z) ≤ dist x w + dist w (p z) := dist_triangle _ _ _
        _ < r + K * r := by
          apply add_lt_add_of_lt_of_le
          · rw [dist_comm]
            exact mem_ball.mp (hsub hw)
          · simpa only [hs] using (hp.dist_le_mul (f w) z).trans
              (mul_le_mul_of_nonneg_left hwz K.coe_nonneg)
        _ = (1 + K : ℝ) * r := by ring
    refine mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hA⟩, ?_⟩
    exact mem_closedBall.mpr (by rw [Real.dist_eq]; exact (abs_dist_sub_le _ _ _).trans hwz)
  have hfin : volume (⋃ z ∈ G, I z) ≠ ∞ :=
    ((measure_biUnion_finset_le G I).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_closedBall_lt_top)).ne
  calc
    L ≤ volume.real (Icc 0 L) := by rw [Real.volume_real_Icc, sub_zero]; exact le_max_left _ _
    _ ≤ volume.real (⋃ z ∈ G, I z) := measureReal_mono hcov hfin
    _ ≤ ∑ z ∈ G, volume.real (I z) := measureReal_biUnion_finset_le G I
    _ = ∑ _z ∈ G, 2 * r := Finset.sum_congr rfl fun _ _ => Real.volume_real_closedBall hr.le
    _ = _ := by
      unfold G
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : A z
      · rw [ite_eq_left hz, indicator_of_mem hz]
      · rw [ite_eq_right hz, indicator_of_notMem hz]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {s d t θ : ℝ} {E : Set X}

/-- Integrate the local multiplicity bound over an arbitrary set of
centers. Recenter the projected balls at a center in this set when
possible, losing at most a factor two in the radius. -/
theorem local_cover_mass (hf : Continuous f) (hp : LipschitzWith K p)
    (hs : Function.LeftInverse p f) (hr : 0 < r) (hL : 0 ≤ L)
    (he : ∀ x ∈ E, Excursion f x r L ∧ ball x r ⊆ U ∧
      μ.real (closedBall x (2 * (1 + K : ℝ) * r)) ≤ (2 * (1 + K : ℝ) * r) ^ s)
    (hc : ∀ y ∈ f '' U, ∃ z ∈ F, dist y z ≤ r) :
    L * μ.real E ≤ F.card * ((2 * (1 + K : ℝ) * r) ^ s * (2 * r)) := by
  let R := (1 + K : ℝ) * r
  let g (z : Y) := (ball (p z) R).indicator (fun _ => 2 * r)
  let ν := μ.restrict E
  have hv (x : X) : ν.real (ball x R) ≤ (2 * (1 + K : ℝ) * r) ^ s := by
    rw [show ν = μ.restrict E by rfl,measureReal_restrict_apply measurableSet_ball]
    rcases (ball x R ∩ E).eq_empty_or_nonempty with h | ⟨y,hy,hE⟩
    · rw [h,measureReal_empty]
      positivity
    refine (measureReal_mono ?_).trans (he y hE).2.2
    intro z hz
    rw [mem_closedBall,mul_assoc 2,two_mul]
    exact (dist_triangle_right _ _ x).trans
      (add_le_add (mem_ball.mp hz.1).le (mem_ball.mp hy).le)
  have hi : ∀ z ∈ F, Integrable (g z) ν :=
    fun z _ => (integrable_const _).indicator measurableSet_ball
  have hn : 0 ≤ᵐ[ν] fun x => ∑ z ∈ F, g z x :=
    Eventually.of_forall fun x => Finset.sum_nonneg fun z _ =>
      indicator_nonneg (fun _ _ => by positivity) x
  calc
    L * μ.real E = L * ν.real E := by rw [show ν = μ.restrict E by rfl,measureReal_restrict_apply_self]
    _ ≤ L * ν.real {x | L ≤ ∑ z ∈ F, g z x} :=
      mul_le_mul_of_nonneg_left (measureReal_mono fun x hx =>
        local_multiplicity (he x hx).1 hr hf hp hs (he x hx).2.1 hc) hL
    _ ≤ ∫ x, ∑ z ∈ F, g z x ∂ν :=
      mul_meas_ge_le_integral_of_nonneg hn (integrable_finsetSum F hi) L
    _ = ∑ z ∈ F, ∫ x, g z x ∂ν := integral_finsetSum F hi
    _ ≤ ∑ _z ∈ F, (2 * (1 + K : ℝ) * r) ^ s * (2 * r) := by
      refine Finset.sum_le_sum fun z _ => ?_
      unfold g
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hv (p z)) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

variable [SecondCountableTopology X]

/-- Estimates at a single angular power and a single subcritical base
exponent. The excursion assumption is only needed over `U`. -/
theorem local_coverGrowth (hf : Continuous f) (hp : LipschitzWith K p)
    (hs : Function.LeftInverse p f) (hvol : μ ≪ (μH[d] : Measure X))
    (hU : IsOpen U) (hpos : 0 < μ U) (hsd : s < d)
    (ho : ∀ᵐ x ∂μ.restrict U, ∀ᶠ r : ℝ in 𝓝[>] 0, Excursion f x r (r ^ θ)) :
    CoverGrowth (f '' U) (s + 1 - θ) := by
  have hscale : Tendsto (fun r : ℝ => 2 * (1 + K : ℝ) * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using h.const_mul (2 * (1 + K : ℝ))
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    change 0 < 2 * (1 + K : ℝ) * r
    positivity
  let : NeZero (μ.restrict U) := ⟨mt Measure.restrict_eq_zero.mp hpos.ne'⟩
  have ha : ∀ᵐ x ∂μ.restrict U, ∀ᶠ r : ℝ in 𝓝[>] 0, Excursion f x r (r ^ θ) ∧
      ball x r ⊆ U ∧ μ.real (closedBall x (2 * (1 + K : ℝ) * r)) ≤
        (2 * (1 + K : ℝ) * r) ^ s := by
    filter_upwards [ho,ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae (ae_closedBall_le_rpow_of_ac_hausdorff hvol hsd)] with x hx hu hb
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU x hu
    filter_upwards [hx,hscale.eventually hb,Ioo_mem_nhdsGT hδ] with r he hv hr
    exact ⟨he,(ball_subset_ball hr.2.le).trans hball,hv⟩
  obtain ⟨E,hE,he⟩ := exists_uniform_radius ha
  have hE' : 0 < μ.real E := ENNReal.toReal_pos
    (hE.trans_le (Measure.restrict_le_self E)).ne' (measure_ne_top μ E)
  refine ⟨μ.real E / (2 * (2 * (1 + K : ℝ)) ^ s),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with r hr h
  change 0 < r at hr
  intro F hc
  have hm := local_cover_mass hf hp hs hr (Real.rpow_nonneg hr.le θ) h hc
  apply le_of_mul_le_mul_right _ (show 0 < (2 * (1 + K : ℝ) * r) ^ s * (2 * r) by positivity)
  refine le_trans (le_of_eq ?_) hm
  rw [show -(s + 1 - θ) = θ - (s + 1) by ring, Real.rpow_sub hr,
    Real.rpow_add hr, Real.rpow_one, Real.mul_rpow (by positivity) hr.le]
  field_simp

/-- A local lower box estimate in the original ambient metric. The
finite covers can use arbitrary centers, including centers outside
the chart or the graph. -/
theorem local_lowerBoxDim_graph (hf : Continuous f) (hp : LipschitzWith K p)
    (hs : Function.LeftInverse p f) (hvol : μ ≪ (μH[d] : Measure X))
    (hU : IsOpen U) (hpos : 0 < μ U) (ht : t < 1)
    (ho : ∀ θ : ℝ, t < θ → θ < 1 → ∀ᵐ x ∂μ.restrict U,
      ∀ᶠ r : ℝ in 𝓝[>] 0, Excursion f x r (r ^ θ)) :
    ENNReal.ofReal (d + 1 - t) ≤ lowerBoxDim (f '' U) := by
  have h : Tendsto (fun s : ℝ => s + 1 - t) (𝓝[<] d) (𝓝 (d + 1 - t)) :=
    ((continuous_id.add continuous_const).sub continuous_const).continuousWithinAt
  apply le_of_tendsto (ENNReal.tendsto_ofReal h)
  filter_upwards [self_mem_nhdsWithin] with s hsd
  have h' : Tendsto (fun θ : ℝ => s + 1 - θ) (𝓝[>] t) (𝓝 (s + 1 - t)) :=
    (continuous_const.sub continuous_id').continuousWithinAt
  apply le_of_tendsto (ENNReal.tendsto_ofReal h')
  filter_upwards [Ioo_mem_nhdsGT ht] with θ hθ
  exact (local_coverGrowth hf hp hs hvol hU hpos hsd (ho θ hθ.1 hθ.2)).le_lowerBoxDim

end
end SmoothDynamics.GraphPacking
