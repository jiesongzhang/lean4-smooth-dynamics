module

public import PesinBridge.DArcSingular
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The planar obstruction from lifted center arcs

A Lipschitz map of a planar parameter domain takes null sets to null
sets. If every time slice at fixed initial parameter follows a center
arc, the entire part of its image with positive exponent is null.
The parameterizations may have different speeds and lengths. No
measurable choice of their lifts is required.
-/

@[expose] public section

open MeasureTheory Set Filter SmoothDynamics.GrowthTransport
open scoped Topology NNReal

namespace InvariantGraphs.CenterArc

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → V} {γ : ℝ → V} {z : V →L[ℝ] ℝ} {D K l r : ℝ}
    {proj : V → X} {f : X → X} {e : X → V} {d : X → ℝ}

/-- On a regular arc, arclength and parameter give the same null sets. -/
theorem InvariantLine.param_ac (h : InvariantLine F proj f e d) (hg : ContDiff ℝ 1 γ)
    (htan : Tangent proj e γ l r) :
    volume.restrict (Icc l r) ≪ arcLengthMeasure γ l r := by
  refine withDensity_absolutelyContinuous'
    hg.continuous_deriv_one.norm.measurable.ennreal_ofReal.aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  obtain ⟨a,ha,he⟩ := htan t ht
  rw [he,norm_smul,h.unit,mul_one,Real.norm_eq_abs]
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr ha)).ne'

theorem InvariantLine.ae_param (h : InvariantLine F proj f e d)
    (hg : ContDiff ℝ 1 γ) (hlr : l ≤ r) (htan : Tangent proj e γ l r)
    (hD : ∀ p, |z (F p) - z p| ≤ D) (hK : 0 ≤ K)
    (hcone : ∀ x, 1 ≤ K * |z (e x)|) :
    ∀ᵐ t ∂volume, t ∈ Icc l r → proj (γ t) ∉ positiveSet f d :=
  (ae_restrict_iff' measurableSet_Icc).mp ((h.param_ac hg htan).ae_le
    (h.ae_no_positive_center_rate hg hlr htan hD hK hcone))

variable {A : Set ℝ} {P : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} {S : Set (ℝ × ℝ)}

/-- Transfer nullity from each row of a rectangle through a Lipschitz
parameterization. Only continuity on the rectangle is needed for
measurability in Fubini's theorem. -/
theorem area_null (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hL : LipschitzOnWith L P (A ×ˢ Icc l r))
    (h : ∀ y ∈ A, ∀ᵐ t ∂volume, t ∈ Icc l r → P (y,t) ∉ S) :
    volume ((P '' (A ×ˢ Icc l r)) ∩ S) = 0 := by
  classical
  let U := A ×ˢ Icc l r
  let E := U ∩ P ⁻¹' S
  have hU : MeasurableSet U := hA.prod measurableSet_Icc
  have hm : MeasurableSet E := by
    have hc : Measurable (U.piecewise P (fun _ => 0)) :=
      hL.continuousOn.measurable_piecewise continuousOn_const hU
    have he : E = U ∩ (U.piecewise P (fun _ => 0)) ⁻¹' S := by
      ext p
      by_cases hp : p ∈ U <;> simp [E,hp]
    rw [he]
    exact hU.inter (hS.preimage hc)
  have hn : volume E = 0 := by
    rw [Measure.volume_eq_prod]
    apply Measure.measure_prod_null_of_ae_null hm
    apply ae_of_all
    intro y
    change volume (Prod.mk y ⁻¹' E) = 0
    by_cases hy : y ∈ A
    · apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [h y hy] with t ht
      exact fun he => ht he.1.2 he.2
    · exact measure_mono_null (show Prod.mk y ⁻¹' E ⊆ (∅ : Set ℝ) from
        fun _ he => (hy he.1.1).elim) measure_empty
  have hi := (hL.mono (show E ⊆ U from inter_subset_left)).hausdorffMeasure_image_le
    (show 0 ≤ (2:ℝ) by norm_num)
  rw [hausdorffMeasure_prod_real, hn, mul_zero] at hi
  refine measure_mono_null ?_ (le_bot_iff.mp hi)
  rintro _ ⟨⟨p,hp,rfl⟩,hs⟩
  exact ⟨p,⟨hp,hs⟩,rfl⟩

variable [MeasurableSpace X] {chart : ℝ × ℝ → X}

/-- The positive-rate subset of the image has zero area, even in a
chart where different points can have different exponents. -/
theorem InvariantLine.area_null (h : InvariantLine F proj f e d)
    (hf : Measurable f) (hd : Measurable d) (hchart : Measurable chart)
    (hD : ∀ p, |z (F p) - z p| ≤ D) (hK : 0 ≤ K)
    (hcone : ∀ x, 1 ≤ K * |z (e x)|) (hA : MeasurableSet A) (hlr : l ≤ r)
    (hL : LipschitzOnWith L P (A ×ˢ Icc l r))
    (harc : ∀ y ∈ A, ∃ γ : ℝ → V, ContDiff ℝ 1 γ ∧ Tangent proj e γ l r ∧
      ∀ t ∈ Icc l r, proj (γ t) = chart (P (y,t))) :
    volume ((P '' (A ×ˢ Icc l r)) ∩ chart ⁻¹' positiveSet f d) = 0 := by
  apply CenterArc.area_null hA ((measurableSet_positiveSet hf hd h.nonzero).preimage hchart) hL
  intro y hy
  obtain ⟨γ,hg,htan,he⟩ := harc y hy
  filter_upwards [h.ae_param hg hlr htan hD hK hcone] with t ht ht'
  rw [mem_preimage,← he t ht']
  exact ht ht'

end InvariantGraphs.CenterArc
