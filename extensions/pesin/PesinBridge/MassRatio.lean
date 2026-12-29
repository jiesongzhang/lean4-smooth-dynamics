module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Mass ratios for a measurable observation

A measurable diagonal lets us integrate over pairs with the same label
without enumerating the atoms of either distribution. Non-atomic fibers
contribute zero after exchanging the two integrals.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InvariantGraphs

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

/-- Tonelli bound for the ratio of the two masses of the observed label.
The reference law need not be supported on positive-mass fibers. -/
theorem lintegral_mass_ratio_le_total (ρ σ : Measure X) [SFinite ρ] [SFinite σ]
    {c : X → Y} (hc : Measurable c) :
    (∫⁻ y, σ {w | c w = c y} / ρ {w | c w = c y} ∂ρ) ≤ σ univ := by
  let A (y : X) := {w | c w = c y}
  have hA (y : X) : MeasurableSet (A y) := measurableSet_eq_fun hc measurable_const
  have he : MeasurableSet {p : X × X | c p.2 = c p.1} :=
    measurableSet_eq_fun (hc.comp measurable_snd) (hc.comp measurable_fst)
  have hq : Measurable (fun y => ρ (A y)) := measurable_measure_prodMk_left he
  let G (y z : X) := (A y).indicator (fun _ => (ρ (A y))⁻¹) z
  have hG : Measurable (Function.uncurry G) := by
    change Measurable ({p : X × X | c p.2 = c p.1}.indicator (fun p => (ρ (A p.1))⁻¹))
    exact (hq.comp measurable_fst).inv.indicator he
  have hrow (y : X) : σ (A y) / ρ (A y) = ∫⁻ z, G y z ∂σ := by
    unfold G
    rw [lintegral_indicator_const (hA y), mul_comm]
    rfl
  have hcol (z : X) : (∫⁻ y, G y z ∂ρ) ≤ 1 := by
    have hg : (fun y => G y z) = (A z).indicator (fun _ => (ρ (A z))⁻¹) := by
      funext y
      by_cases h : c z = c y
      · have ha : A y = A z := by unfold A; rw [h]
        rw [show G y z = (ρ (A y))⁻¹ from indicator_of_mem (show z ∈ A y from h) _,
          indicator_of_mem (show y ∈ A z from h.symm), ha]
      · exact (indicator_of_notMem (show z ∉ A y from h) _).trans
          (indicator_of_notMem (show y ∉ A z from Ne.symm h) _).symm
    rw [hg, lintegral_indicator_const (hA z), mul_comm]
    exact ENNReal.div_self_le_one
  change (∫⁻ y, σ (A y) / ρ (A y) ∂ρ) ≤ _
  simp_rw [hrow]
  rw [lintegral_lintegral_swap (f := G) hG.aemeasurable]
  simpa using (lintegral_mono (μ := σ) hcol)

/-- The expected mass ratio under the reference probability is at most one. -/
theorem lintegral_mass_ratio_le (ρ σ : Measure X) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ] {c : X → Y} (hc : Measurable c) :
    (∫⁻ y, σ {w | c w = c y} / ρ {w | c w = c y} ∂ρ) ≤ 1 := by
  simpa only [measure_univ] using lintegral_mass_ratio_le_total ρ σ hc

/-- Agreement at the observed positive-mass fibers of the first law forces
equality of both label laws. Only one almost-everywhere hypothesis is used
for the comparison of the two masses. -/
theorem map_eq_of_mass_eq (ρ σ : Measure X) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ] {c : X → Y} (hc : Measurable c)
    (hpos : ∀ᵐ y ∂ρ, 0 < ρ {w | c w = c y})
    (heq : ∀ᵐ y ∂ρ, σ {w | c w = c y} = ρ {w | c w = c y}) :
    ρ.map c = σ.map c := by
  have : IsProbabilityMeasure (ρ.map c) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (σ.map c) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  apply Measure.eq_of_le_of_isProbabilityMeasure
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hc hs, Measure.map_apply hc hs]
  let B := c ⁻¹' s
  have hB : MeasurableSet B := hc hs
  have h := lintegral_mass_ratio_le_total ρ (σ.restrict B) hc
  rw [Measure.restrict_apply_univ] at h
  refine le_trans ?_ h
  change ρ B ≤ _
  rw [← one_mul (ρ B), ← lintegral_indicator_const hB]
  apply lintegral_mono_ae
  filter_upwards [hpos, heq] with y hy hey
  by_cases hb : y ∈ B
  · have hsub : {w | c w = c y} ⊆ B := by
      intro w hw
      change c w ∈ s
      rw [show c w = c y from hw]
      exact hb
    rw [indicator_of_mem hb, Measure.restrict_apply (measurableSet_eq_fun hc measurable_const),
      inter_eq_left.mpr hsub, hey, ENNReal.div_self hy.ne' (measure_ne_top ρ _)]
  · rw [indicator_of_notMem hb]
    exact bot_le

end InvariantGraphs
