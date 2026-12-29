import TheoremBExact
import TheoremBBridge.SpectrumCenter

/-!
# Fast conditional measures of a measurable graph

A direction faster than every base exponent has atoms in its
conditional probabilities. No uniform bound on the inverse, global
description of the fast level sets, or regularity of the section is
needed. We also compare two nontrivial levels across a spectral gap.
-/

open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs InvariantGraphs.SpectralOrder
open SmoothDynamics.ConditionalTower SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped ENNReal NNReal

namespace LedrappierYoung

section Section

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ᵐ Y} {T : X ≃ᵐ X} {proj : Y → X} {φ : X → Y}
    {L : Label Y} {B : Label X} {χ η t u : ℝ}
    {k : ℕ} {r : Fin k → ℝ} {K : ℝ≥0}

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
/-- An invariant graph lifts a base atom of the projected law to the
center of the conditional measure, even for a merely measurable graph. -/
theorem atom_of_section (hp : Measurable proj) (hφ : MeasurePreserving φ μ ν)
    (hid : Function.LeftInverse proj φ)
    (ho : ∀ᵐ z ∂ν, 0 < (L.law ν z).real {w | proj w = proj z}) :
    ∀ᵐ z ∂ν, 0 < (L.law ν z) {z} := by
  have he : ∀ᵐ z ∂ν, φ (proj z) = z := by
    rw [← hφ.map_eq]
    exact (ae_map_iff hφ.measurable.aemeasurable
      (measurableSet_eq_fun (hφ.measurable.comp hp) measurable_id)).mpr
      (.of_forall fun x => congrArg φ (hid x))
  filter_upwards [he, ae_ae_condExpKernel L.le he, ho] with z hz h hoz
  have hh : {w | proj w = proj z} ≤ᵐ[L.law ν z] ({z} : Set Y) := by
    filter_upwards [h] with w hw heq
    exact hw.symm.trans ((congrArg φ heq).trans hz)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hoz)
    (ENNReal.ofReal_toReal_le.trans (measure_mono_ae hh))

omit [IsProbabilityMeasure μ] in
/-- A very fast direction on a graph has zero conditional dimension. -/
theorem FastPartition.zero_of_graph (H : FastPartition ν F.toEquiv χ L)
    (S : LeafSpectrum μ T.toEquiv (range r))
    (hp : MeasurePreserving proj ν μ) (h : Function.Semiconj proj F T)
    (hl : LipschitzWith K proj) (hi : Continuous T.symm)
    (hφ : MeasurePreserving φ μ ν) (hid : Function.LeftInverse proj φ)
    (hc : 0 < χ) (hall : ∀ i, r i < χ)
    (hd : ∀ᵐ z ∂ν, HasLocalDimension (L.law ν z) z t) : t = 0 := by
  obtain ⟨x, hx, hm⟩ := (hd.and (atom_of_section hp.measurable hφ hid
    (S.observed_point hp h hl hi hc H hall))).exists
  let : IsProbabilityMeasure (L.law ν x) := by unfold Label.law; infer_instance
  exact tendsto_nhds_unique hx.2 (atom_dimension hm).2

/-- Equal total entropies imply a comparison with the first available
base level at or above the cutoff. The cut need not be a base exponent. -/
theorem FastPartition.entropy_le (H : FastPartition ν F.toEquiv χ L)
    (G : FastPartition μ T.toEquiv η B)
    (S : LeafSpectrum μ T.toEquiv (range r))
    (he : MeasurePreserving F ν ν) (ht : MeasurePreserving T μ μ)
    (hp : MeasurePreserving proj ν μ) (h : Function.Semiconj proj F T)
    (hl : LipschitzWith K proj) (hi : Continuous T.symm)
    (ha : ObservationData ν F L t) (hb : ObservationData μ T B u)
    (hc : 0 < χ) (hmin : IsLeast (range r ∩ Ici χ) η)
    (heq : ksEntropy ν F = ksEntropy μ T) (hfin : ksEntropy ν F ≠ ⊤) : t ≤ u := by
  have hcmp := ObservationData.factor_le he ht hp h ha hb hfin
    (S.observed hp h hl hi hc H hmin G)
  rwa [heq, sub_self, add_zero] at hcmp

end Section

end LedrappierYoung
