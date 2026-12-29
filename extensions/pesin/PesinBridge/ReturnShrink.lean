import PesinBridge.PositiveStep

/-!
# Shrinking return atoms and positive reference mass

At each visit of the center to the prescribed block an atom of the future
label pulls back into an exponentially small ball. In the other direction,
an inner tube at the image gives an inner tube at the starting point by
continuity. Neither argument uses monotonicity of the partition.
-/

open Filter Topology MeasureTheory Set

namespace InvariantGraphs

/-- Almost every forward orbit enters a measurable positive-measure set
arbitrarily late. The initial point need not lie in that set. -/
theorem ae_frequently_forward_mem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → X} (he : Ergodic g μ) {D : Set X}
    (hD : MeasurableSet D) (hpos : 0 < μ D) :
    ∀ᵐ x ∂μ, ∃ᶠ n : ℕ in atTop, g^[n] x ∈ D := by
  let A := ⋃ k : ℕ, (g^[k]) ⁻¹' D
  have hm : MeasurableSet A := MeasurableSet.iUnion fun k => hD.preimage (he.measurable.iterate k)
  have hsub : g ⁻¹' A ⊆ A := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (show g x ∈ A from hx)
    exact mem_iUnion.mpr ⟨k + 1, hk⟩
  have hfull : ∀ᵐ x ∂μ, x ∈ A := by
    rcases he.ae_empty_or_univ_of_preimage_ae_le hm.nullMeasurableSet hsub.eventuallySubset
      with hzero | huniv
    · have hDA : D ⊆ A := fun _ hx => mem_iUnion.mpr ⟨0, hx⟩
      exact (hpos.ne' (measure_mono_null hDA (ae_eq_empty.mp hzero))).elim
    · exact eventuallyEqSet_univ.mp huniv
  have hrec := he.toMeasurePreserving.conservative.ae_forall_image_mem_imp_frequently_image_mem
    hD.nullMeasurableSet
  filter_upwards [hfull, hrec] with x hx hret
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  exact hret k hk

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {f : X ≃ X} {a : X → Y} {t R : ℝ} {D : Set X}

/-- Infinitely many single-time atoms are contained in any prescribed
ball around the center. Only the returning centers require a tube bound. -/
theorem ae_frequently_atom_subset_ball_of_tube [IsFiniteMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hD : MeasurableSet D) (hpos : 0 < μ D)
    (hout : ∀ x ∈ D, {y | a y = a x} ⊆ Tube f t R x) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
      {y | a (f^[n] y) = a (f^[n] x)} ⊆ Metric.ball x ε := by
  have hd : Tendsto (fun n : ℕ => Real.exp (-(t * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
  have hlim : Tendsto (fun n : ℕ => R * Real.exp (-t * n)) atTop (𝓝 0) := by
    simpa only [neg_mul, mul_zero] using hd.const_mul R
  filter_upwards [ae_frequently_forward_mem he hD hpos] with x hx ε hε
  refine (hx.and_eventually (hlim.eventually_lt_const hε)).mono fun n hn y hy => ?_
  have h := hout (f^[n] x) hn.1 (show f^[n] y ∈ {z | a z = a (f^[n] x)} from hy) n
  have hi : Function.LeftInverse (⇑f.symm) (⇑f) := f.symm_apply_apply
  rw [hi.iterate n x, hi.iterate n y] at h
  rw [Metric.mem_ball, dist_comm]
  exact h.trans_lt hn.2

/-- Return atoms give arbitrarily small sets around almost every point. -/
theorem ae_atom_shrinks_of_tube [IsFiniteMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hD : MeasurableSet D) (hpos : 0 < μ D)
    (hout : ∀ x ∈ D, {y | a y = a x} ⊆ Tube f t R x) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      {y | a (f^[n] y) = a (f^[n] x)} ⊆ Metric.ball x ε :=
  (ae_frequently_atom_subset_ball_of_tube he ht hD hpos hout).mono
    fun _ hx ε hε => (hx ε hε).exists

/-- A positive inner radius persists at each finite future time. -/
theorem ae_tube_subset_atom (hf : MeasurePreserving f μ μ) (hc : Continuous f)
    (hinner : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ {y | a y = a x}) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧
      Tube f t r x ⊆ {y | a (f^[n] y) = a (f^[n] x)} := by
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [(hf.iterate n).quasiMeasurePreserving.ae hinner] with x hx
  obtain ⟨R, hR, hsub⟩ := hx
  obtain ⟨r, hr, hmap⟩ := exists_tube_mapsTo_iterate hc x t n hR
  exact ⟨r, hr, fun _ hy => hsub (hmap hy)⟩

/-- Each future atom has positive mass for any family of reference measures
with tube support. No measurability of the family is required. -/
theorem ae_reference_atom_pos {K : X → Measure X}
    (hf : MeasurePreserving f μ μ) (hc : Continuous f)
    (hinner : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ {y | a y = a x})
    (hs : ∀ᵐ x ∂μ, TubeSupport f t x (K x)) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < K x {y | a (f^[n] y) = a (f^[n] x)} := by
  filter_upwards [ae_tube_subset_atom hf hc hinner, hs] with x hx hsx n
  obtain ⟨r, hr, hsub⟩ := hx n
  exact (hsx.tube_pos hr).trans_le (measure_mono hsub)

end InvariantGraphs
