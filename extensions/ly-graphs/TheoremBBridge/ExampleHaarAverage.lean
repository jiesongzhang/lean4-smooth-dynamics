import TheoremBBridge.ExampleHaarSlice

/-!
# Averaging along atoms preserves Haar probability

To reverse a sample at parameter u, take the sampled point as the new
origin and use parameter -u. This change of variables preserves the
product of Haar probability and length, and the normalizing length is
the same at the two endpoints.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InvariantGraphs.ExampleCat.LeafLength
noncomputable section

variable {Y : Type} [mY : MeasurableSpace Y] [MeasurableEq Y] {a : X → Y}
    {s : Set X}

def density (a : X → Y) (s : Set X) (x : X) (u : ℝ) : ℝ≥0∞ :=
  (window a x s).indicator (fun _ => (len a x)⁻¹) u

theorem measurable_density (ha : Measurable a) (hs : MeasurableSet s) :
    Measurable (Function.uncurry (density a s)) :=
  (((measurable_len ha).comp measurable_fst).inv).indicator (measurable_window_pair ha hs)

theorem normalized_density (ha : Measurable a) (hs : MeasurableSet s) (x : X) :
    normalized ha x s = ∫⁻ u, density a s x u := by
  unfold density
  rw [normalized_apply,slice_apply _ hs,lintegral_indicator (measurable_window ha x hs),
    setLIntegral_const]

private theorem reverse_integral (ha : Measurable a) (hs : MeasurableSet s)
    (x : X) (hx : 0 < len a x ∧ len a x ≠ ∞) :
    (∫⁻ u, density a s (E (-u) x) u) = s.indicator 1 x := by
  have hm : Measurable (fun u : ℝ => density a s (E (-u) x) u) :=
    (measurable_density ha hs).comp
      (((continuous_orbit x).measurable.comp measurable_neg).prodMk measurable_id)
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hm]
  have he (u : ℝ) : density a s (E (- -u) x) (-u) =
      (window a x univ).indicator (fun _ => (len a x)⁻¹ * s.indicator 1 x) u := by
    rw [neg_neg]
    have hi : E (-u) (E u x) = x := by rw [E_add,neg_add_cancel,E_zero]
    by_cases hu : a (E u x) = a x
    · have hl : len a (E u x) = len a x := congrArg (fun m : Measure X => m univ)
        (slice_translate ha hu)
      by_cases hh : x ∈ s <;> simp [density,window,hi,hu,hl,hh]
    · have hne := Ne.symm hu
      simp [density,window,hi,hne,hu]
  simp only [he]
  rw [lintegral_indicator (measurable_window ha x MeasurableSet.univ),
    setLIntegral_const, ← slice_apply _ MeasurableSet.univ]
  change (len a x)⁻¹ * s.indicator 1 x * len a x = s.indicator 1 x
  rw [mul_right_comm,ENNReal.inv_mul_cancel hx.1.ne' hx.2,one_mul]

theorem average (ha : Measurable a) (hs : MeasurableSet s)
    (hl : ∀ᵐ x ∂haar, 0 < len a x ∧ len a x ≠ ∞) :
    (∫⁻ x, normalized ha x s ∂haar) = haar s := by
  have hd := measurable_density ha hs
  have hd' : Measurable (Function.uncurry (fun x : X => fun u : ℝ => density a s (E (-u) x) u)) :=
    hd.comp ((continuous_line.measurable.comp
      (measurable_fst.prodMk measurable_snd.neg)).prodMk measurable_snd)
  calc
    _ = ∫⁻ x, ∫⁻ u, density a s x u ∂volume ∂haar :=
      lintegral_congr fun x => normalized_density ha hs x
    _ = ∫⁻ u, ∫⁻ x, density a s x u ∂haar ∂volume :=
      lintegral_lintegral_swap hd.aemeasurable
    _ = ∫⁻ u, ∫⁻ x, density a s (E (-u) x) u ∂haar ∂volume := by
      refine lintegral_congr fun u => ?_
      have hm : Measurable (fun x => density a s x u) := hd.comp measurable_prodMk_right
      exact ((line_preserves (-u)).lintegral_comp hm).symm
    _ = ∫⁻ x, ∫⁻ u, density a s (E (-u) x) u ∂volume ∂haar :=
      (lintegral_lintegral_swap hd'.aemeasurable).symm
    _ = ∫⁻ x, s.indicator 1 x ∂haar :=
      lintegral_congr_ae (hl.mono fun x hx => reverse_integral ha hs x hx)
    _ = _ := lintegral_indicator_one hs

end
end InvariantGraphs.ExampleCat.LeafLength
