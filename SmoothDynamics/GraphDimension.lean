/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Lower Hausdorff dimension and graph measures

The infimum defining lower Hausdorff dimension uses positive Borel sets. A hull
argument allows arbitrary sets of positive outer mass. In particular there is no
need to prove measurability of the image of such a set under an a.e. measurable map.

The final results give a regularity obstruction from dimension gain. The Hölder
constant and the neighborhood of validity may vary from point to point.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

namespace SmoothDynamics.GraphDimension

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

section Measure

variable [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {f : X → Y} {p : Y → X} {K : ℝ≥0} {s : Set X}

/-- Lower Hausdorff dimension, with value infinity for the zero measure. -/
noncomputable def lowerHD (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (s : Set X) (_ : MeasurableSet s) (_ : 0 < μ s), dimH s

/-- Positive **outer** mass suffices. For each exponent giving Hausdorff measure zero,
take a measurable hull with respect to that Hausdorff measure. -/
theorem lowerHD_le_dimH [BorelSpace X] (hs : 0 < μ s) : lowerHD μ ≤ dimH s := by
  rw [dimH_eq_iInf]
  refine le_iInf fun d => le_iInf fun hd => ?_
  have hpos := hs.trans_le (measure_mono (subset_toMeasurable μH[d] s))
  refine iInf_le_of_le (toMeasurable μH[d] s)
    (iInf_le_of_le (measurableSet_toMeasurable _ _) (iInf_le_of_le hpos ?_))
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [measure_toMeasurable, hd]
  exact ENNReal.zero_ne_top

omit [MetricSpace X] in
/-- The graph bound on every positive set, without continuity or injectivity. -/
theorem lowerHD_map_le_dimH_image [BorelSpace Y] (hf : AEMeasurable f μ) (hs : 0 < μ s) :
    lowerHD (μ.map f) ≤ dimH (f '' s) :=
  lowerHD_le_dimH (hs.trans_le (Measure.le_map_apply_image hf s))

omit [MetricSpace X] in
/-- The lower dimension of the image measure is exactly the infimum of image
dimensions over positive sets of the source. -/
theorem lowerHD_map_eq_iInf [BorelSpace Y] (hf : AEMeasurable f μ) :
    lowerHD (μ.map f) = ⨅ (s : Set X) (_ : 0 < μ s), dimH (f '' s) := by
  refine le_antisymm (le_iInf₂ fun _ hs => lowerHD_map_le_dimH_image hf hs) ?_
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun hp => ?_
  rw [Measure.map_apply_of_aemeasurable hf ht] at hp
  exact iInf₂_le_of_le (f ⁻¹' t) hp (dimH_mono (image_preimage_subset f t))

variable [BorelSpace X] [BorelSpace Y]

/-- A Lipschitz factor cannot increase lower Hausdorff dimension. -/
theorem lowerHD_map_le_of_lipschitz (hf : LipschitzWith K f) :
    lowerHD (μ.map f) ≤ lowerHD μ := by
  refine le_iInf fun s => le_iInf fun _ => le_iInf fun hs => ?_
  exact (lowerHD_map_le_dimH_image hf.continuous.measurable.aemeasurable hs).trans
    (hf.dimH_image_le s)

omit [BorelSpace X] in
/-- A countable conull cover of Lipschitz pieces also suffices. Neither the pieces
nor their images have to be measurable. -/
theorem lowerHD_map_le_of_countably_lipschitz {ι : Type*} [Countable ι]
    (hf : AEMeasurable f μ) {P : ι → Set X} (hcov : ∀ᵐ x ∂μ, ∃ i, x ∈ P i)
    (hl : ∀ i, ∃ C, LipschitzOnWith C f (P i)) : lowerHD (μ.map f) ≤ lowerHD μ := by
  refine le_iInf fun s => le_iInf fun _ => le_iInf fun hs => ?_
  have hmass : μ s ≤ μ (⋃ i, s ∩ P i) := by
    apply measure_mono_ae
    filter_upwards [hcov] with x hx
    obtain ⟨i, hi⟩ := hx
    exact fun hxs => mem_iUnion_of_mem i ⟨hxs, hi⟩
  obtain ⟨i, hi⟩ := exists_measure_pos_of_not_measure_iUnion_null (hs.trans_le hmass).ne'
  obtain ⟨_, hL⟩ := hl i
  exact (lowerHD_map_le_dimH_image hf hi).trans
    ((hL.mono inter_subset_right).dimH_image_le.trans (dimH_mono inter_subset_left))

/-- A Lipschitz projection suffices even for an almost everywhere section. -/
theorem lowerHD_le_of_section (hf : AEMeasurable f μ) (hp : LipschitzWith K p)
    (hsec : p ∘ f =ᵐ[μ] id) : lowerHD μ ≤ lowerHD (μ.map f) := by
  have h := lowerHD_map_le_of_lipschitz (μ := μ.map f) hp
  rwa [AEMeasurable.map_map_of_aemeasurable hp.continuous.measurable.aemeasurable hf,
    Measure.map_congr hsec, Measure.map_id] at h

/-- An a.e. section with a countable conull cover of Lipschitz pieces preserves
lower Hausdorff dimension under a Lipschitz projection. -/
theorem lowerHD_eq_of_countably_lipschitz_section {ι : Type*} [Countable ι]
    (hf : AEMeasurable f μ) (hp : LipschitzWith K p) (hsec : p ∘ f =ᵐ[μ] id)
    {P : ι → Set X} (hcov : ∀ᵐ x ∂μ, ∃ i, x ∈ P i)
    (hl : ∀ i, ∃ C, LipschitzOnWith C f (P i)) : lowerHD (μ.map f) = lowerHD μ :=
  le_antisymm (lowerHD_map_le_of_countably_lipschitz hf hcov hl)
    (lowerHD_le_of_section hf hp hsec)

/-- Every positive piece of the graph has dimension at least the base exponent
when the base measure is absolutely continuous in that dimension. -/
theorem section_dimH_ge {d : ℝ≥0} (hμ : μ ≪ μH[d]) (hf : AEMeasurable f μ)
    (hp : LipschitzWith K p) (hsec : p ∘ f =ᵐ[μ] id) (hs : 0 < μ s) :
    (d : ℝ≥0∞) ≤ dimH (f '' s) := by
  have hd : (d : ℝ≥0∞) ≤ lowerHD μ := by
    refine le_iInf fun t => le_iInf fun _ => le_iInf fun ht => ?_
    exact le_dimH_of_hausdorffMeasure_ne_zero (fun h => ht.ne' (hμ h))
  exact hd.trans ((lowerHD_le_of_section hf hp hsec).trans (lowerHD_map_le_dimH_image hf hs))

/-- One Lipschitz piece of positive outer mass already forces the lower graph
dimension to equal the full dimension of the base under these volume hypotheses. -/
theorem lowerHD_eq_of_lipschitz_piece {d L : ℝ≥0} (hμ : μ ≪ μH[d])
    (hd : dimH (univ : Set X) ≤ d) (hf : AEMeasurable f μ) (hp : LipschitzWith K p)
    (hsec : p ∘ f =ᵐ[μ] id) (hs : 0 < μ s) (hl : LipschitzOnWith L f s) :
    lowerHD (μ.map f) = d := by
  refine le_antisymm ((lowerHD_map_le_dimH_image hf hs).trans
    (hl.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans hd))) ?_
  rw [lowerHD_map_eq_iInf hf]
  exact le_iInf₂ fun _ ht => section_dimH_ge hμ hf hp hsec ht

end Measure

section Regularity

variable [SecondCountableTopology X] {f : X → Y} {s : Set X} {r : ℝ≥0}

/-- Pointwise Hölder control at a center, tested against nearby points of a set.
No common constant or radius for different centers is assumed. -/
def PointwiseHolderWithin (r : ℝ≥0) (f : X → Y) (s : Set X) (x : X) : Prop :=
  ∃ C : ℝ, ∀ᶠ y in 𝓝[s] x, dist (f y) (f x) ≤ C * dist y x ^ (r : ℝ)

/-- A pointwise Hölder bound at every point of a set is sufficient to control
image dimension. Split the set by upper bounds on the constant and the inverse
radius, then apply the locally Hölder theorem separately to each piece. -/
theorem dimH_image_le_of_pointwise (hr : 0 < r)
    (h : ∀ x ∈ s, PointwiseHolderWithin r f s x) :
    dimH (f '' s) ≤ dimH s / r := by
  let P (n m : ℕ) : Set X := {x ∈ s | ∀ y ∈ s, dist y x < 1 / (m + 1 : ℝ) →
    dist (f y) (f x) ≤ (n : ℝ) * dist y x ^ (r : ℝ)}
  have hcov : s ⊆ ⋃ n, ⋃ m, P n m := by
    intro x hx
    obtain ⟨C, hC⟩ := h x hx
    obtain ⟨δ, hδ, hb⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hC
    obtain ⟨n, hn⟩ := exists_nat_ge C
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion_of_mem n (mem_iUnion_of_mem m ⟨hx, fun y hy hyx => ?_⟩)
    exact (hb ⟨Metric.mem_ball.mpr (hyx.trans hm), hy⟩).trans
      (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg dist_nonneg _))
  refine (dimH_mono (image_mono hcov)).trans ?_
  simp only [image_iUnion, dimH_iUnion]
  refine iSup₂_le fun n m => ?_
  have hsub : P n m ⊆ s := fun _ hx => hx.1
  have hle : dimH (P n m) / (r : ℝ≥0∞) ≤ dimH s / r := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (dimH_mono hsub) _
  refine le_trans (dimH_image_le_of_locally_holder_on hr ?_) hle
  intro x _
  let ρ := 1 / (m + 1 : ℝ)
  have hρ : 0 < ρ := one_div_pos.mpr (Nat.cast_add_one_pos _)
  have hb := inter_mem_nhdsWithin (P n m) (ball_mem_nhds x (half_pos hρ))
  refine ⟨n, ball x (ρ / 2) ∩ P n m, by rwa [inter_comm], ?_⟩
  intro y hy z hz
  have hyz : dist y z < ρ := by
    linarith only [dist_triangle_right y z x, Metric.mem_ball.mp hy.1, Metric.mem_ball.mp hz.1]
  have he := ENNReal.ofReal_le_ofReal (hz.2.2 y hy.2.1 hyz)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_rpow_of_nonneg
    dist_nonneg r.coe_nonneg] at he
  simpa only [edist_dist, ENNReal.coe_natCast, ENNReal.ofReal_natCast] using he

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X}

/-- If the pushforward gains enough Hausdorff dimension, pointwise Hölder
regularity of that exponent fails almost everywhere. The exponent is fixed. -/
theorem ae_not_pointwiseHolder_of_gain (hf : AEMeasurable f μ) (hr : 0 < r)
    (hgain : dimH (univ : Set X) / r < lowerHD (μ.map f)) :
    ∀ᵐ x ∂μ, ¬ PointwiseHolderWithin r f univ x := by
  let A := {x | PointwiseHolderWithin r f univ x}
  have h : ∀ x ∈ A, PointwiseHolderWithin r f A x := by
    rintro x ⟨C, hC⟩
    exact ⟨C, hC.filter_mono (nhdsWithin_mono _ (subset_univ _))⟩
  have hzero : μ A = 0 := by
    by_contra hne
    have hle := (lowerHD_map_le_dimH_image hf (pos_iff_ne_zero.mpr hne)).trans
      (dimH_image_le_of_pointwise hr h)
    apply hgain.not_ge
    refine hle.trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (dimH_mono (subset_univ _)) _
  simpa only [ae_iff, not_not] using hzero

/-- In particular a strict gain over the base dimension excludes even a
pointwise Lipschitz bound at almost every center. -/
theorem ae_not_pointwiseLipschitz_of_gain (hf : AEMeasurable f μ)
    (hgain : dimH (univ : Set X) < lowerHD (μ.map f)) :
    ∀ᵐ x ∂μ, ¬ ∃ C : ℝ, ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ C * dist y x := by
  simpa only [PointwiseHolderWithin, nhdsWithin_univ, NNReal.coe_one, Real.rpow_one] using
    ae_not_pointwiseHolder_of_gain hf zero_lt_one (by simpa)

end Regularity

section Differentiability

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [MeasurableSpace E] [MeasurableSpace F] [BorelSpace F]
  {μ : Measure E} {f : E → F}

/-- Strict dimension gain excludes Fréchet differentiability almost everywhere.
No finite-dimensionality assumption on the target is needed. -/
theorem ae_not_differentiableAt_of_gain (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (hf : AEMeasurable f μ)
    (hgain : dimH (univ : Set E) < lowerHD (μ.map f)) :
    ∀ᵐ x ∂μ, ¬ DifferentiableAt 𝕜 f x := by
  let A := {x | DifferentiableAt 𝕜 f x}
  have hd : DifferentiableOn 𝕜 f A :=
    fun _ h => DifferentiableAt.differentiableWithinAt h
  have hz : μ A = 0 := by
    by_contra hne
    exact hgain.not_ge ((lowerHD_map_le_dimH_image hf (pos_iff_ne_zero.mpr hne)).trans
      (hd.dimH_image_le.trans (dimH_mono (subset_univ _))))
  simpa only [ae_iff, not_not] using hz

end Differentiability

end SmoothDynamics.GraphDimension
