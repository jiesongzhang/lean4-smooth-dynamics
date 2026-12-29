import TheoremBBridge.ExampleStableLine
import TheoremBBridge.ExampleHaar

/-!
# Area of a strip between the expanding and contracting lines

A unit square maps to Haar probability by a shear followed by reduction
modulo one. Slicing a double square in the reverse order compares the
area swept out by a stable segment with the length of the initial set
of expanding parameters. The estimate allows arbitrary measurable sets.
-/

open Set MeasureTheory
open scoped ENNReal

namespace InvariantGraphs.ExampleCat
noncomputable section

private def shear (x : X) (z : ℝ × ℝ) : X :=
  (x.1 + (z.1 : UnitAddCircle),
    x.2 + ((catSlope * z.1 : ℝ) : UnitAddCircle) + (z.2 : UnitAddCircle))

private theorem measurable_shear (x : X) : Measurable (shear x) := by
  have hm : Measurable (fun v : ℝ => (v : UnitAddCircle)) :=
    (AddCircle.continuous_mk' 1).measurable
  exact (measurable_const.add (hm.comp measurable_fst)).prodMk
    ((measurable_const.add (hm.comp (measurable_const.mul measurable_fst))).add
      (hm.comp measurable_snd))

private theorem shear_square (x : X) (a : ℝ) {B : Set X} (hB : MeasurableSet B) :
    ((volume.restrict (Ioc a (a+1))).prod (volume.restrict (Ioc (0:ℝ) 1)))
      (shear x ⁻¹' B) = haar B := by
  have h₁ := (measurePreserving_add_left volume x.1).comp (UnitAddCircle.measurePreserving_mk a)
  have hm : Measurable (fun y : UnitAddCircle => volume (Prod.mk y ⁻¹' B)) :=
    measurable_measure_prodMk_left hB
  change _ = ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) B
  rw [Measure.prod_apply (measurable_shear x hB),Measure.prod_apply hB,← h₁.lintegral_comp hm]
  refine lintegral_congr fun t => ?_
  have h₂ := (measurePreserving_add_left volume (x.2 + ((catSlope*t : ℝ) : UnitAddCircle))).comp
    (UnitAddCircle.measurePreserving_mk 0)
  rw [zero_add] at h₂
  exact h₂.measure_preimage ((measurable_prodMk_left (x := x.1 + (t : UnitAddCircle)) hB).nullMeasurableSet)

private theorem shear_double (x : X) {B : Set X} (hB : MeasurableSet B) :
    ((volume.restrict (Ioc (-1:ℝ) 1)).prod (volume.restrict (Ioc (0:ℝ) 1)))
      (shear x ⁻¹' B) = haar B + haar B := by
  have h₁ := shear_square x (-1) hB
  have h₂ := shear_square x 0 hB
  rw [neg_add_cancel] at h₁
  rw [zero_add] at h₂
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1:ℝ) ≤ 0) zero_le_one,
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Measure.add_prod,add_apply,h₁,h₂]

private theorem shear_decomposition (x : X) (t v : ℝ) :
    shear x (t,v) = stableLine (v / (1 + catSlope ^ 2))
      (E (2 * (t + catSlope * (v / (1 + catSlope ^ 2)))) x) := by
  let w := v / (1 + catSlope ^ 2)
  have h₁ : 2 * (t + catSlope * w) / 2 + -catSlope*w = t := by ring
  have h₂ : catSlope * (2 * (t + catSlope * w)) / 2 + w = catSlope*t + v := by
    have hd : 0 < 1 + catSlope ^ 2 := by positivity
    unfold w
    field_simp
    ring
  change shear x (t,v) = stableLine w (E (2 * (t + catSlope * w)) x)
  apply Prod.ext
  · simp only [shear,stableLine,E,add_assoc,← AddCircle.coe_add,h₁]
  · change x.2 + ((catSlope * t : ℝ) : UnitAddCircle) + (v : UnitAddCircle) =
      x.2 + ((catSlope * (2 * (t + catSlope * w)) / 2 : ℝ) : UnitAddCircle) + (w : UnitAddCircle)
    rw [add_assoc,add_assoc,← AddCircle.coe_add,← AddCircle.coe_add,h₂]

variable {A : Set ℝ} {B : Set X} {r : ℝ}

private theorem shear_slice (x : X) (hr' : r ≤ 1) (hA : MeasurableSet A)
    (hA' : ∀ u ∈ A, |u| < 1) (hB : MeasurableSet B)
    (hs : ∀ u ∈ A, ∀ w ∈ Ioc 0 r, stableLine w (E u x) ∈ B)
    (v : ℝ) (hv : v ∈ Ioc 0 (r/2)) :
    ENNReal.ofReal |(2:ℝ)⁻¹| * volume A ≤
      (volume.restrict (Ioc (-1:ℝ) 1)) ((fun t => (t,v)) ⁻¹' (shear x ⁻¹' B)) := by
  let w := v / (1 + catSlope ^ 2)
  have hw : 0 < w := div_pos hv.1 (by positivity)
  have hw' : w ≤ v := div_le_self hv.1.le (le_add_of_nonneg_right (sq_nonneg _))
  have hz : catSlope * w ≤ r / 2 :=
    (mul_le_of_le_one_left hw.le catSlope_mem.2).trans (hw'.trans hv.2)
  have hz' := mul_nonneg catSlope_mem.1 hw.le
  have hm := hA.preimage (measurable_const_mul (2:ℝ))
  rw [← Real.volume_preimage_mul_left (by norm_num : (2:ℝ) ≠ 0),
    ← (measurePreserving_add_right volume (catSlope*w)).measure_preimage hm.nullMeasurableSet,
    Measure.restrict_apply (measurable_prodMk_right (measurable_shear x hB))]
  refine measure_mono ?_
  intro t ht
  change 2 * (t + catSlope * w) ∈ A at ht
  constructor
  · change shear x (t,v) ∈ B
    rw [shear_decomposition]
    exact hs _ ht w ⟨hw,hw'.trans (hv.2.trans (by linarith [hv.1]))⟩
  obtain ⟨hlo,hhi⟩ := abs_lt.mp (hA' _ ht)
  constructor <;> linarith

/-- Stable translations of length `r` over a set of expanding parameters
force a proportional lower bound on area. -/
theorem stable_area (x : X) (hr : 0 < r) (hr' : r ≤ 1)
    (hA : MeasurableSet A) (hA' : ∀ u ∈ A, |u| < 1) (hB : MeasurableSet B)
    (hs : ∀ u ∈ A, ∀ w ∈ Ioc 0 r, stableLine w (E u x) ∈ B) :
    r * volume.real A ≤ 8 * haar.real B := by
  have hsub : Ioc (0:ℝ) (r/2) ⊆ Ioc 0 1 :=
    Ioc_subset_Ioc le_rfl (by linarith)
  have hvol : (ENNReal.ofReal |(2:ℝ)⁻¹| * volume A) * volume (Ioc 0 (r/2)) ≤
      haar B + haar B := by
    rw [← shear_double x hB,Measure.prod_apply_symm (measurable_shear x hB),
      ← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_Ioc (shear_slice x hr' hA hA' hB hs)).trans
      (lintegral_mono_set hsub)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _,measure_ne_top _ _⟩) hvol
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (by positivity),abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)] at h
  unfold Measure.real
  linarith only [h]

end
end InvariantGraphs.ExampleCat
