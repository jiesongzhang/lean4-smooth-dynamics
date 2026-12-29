import TheoremBBridge.ExampleHaarAverage

/-!
# Conditional Haar laws on expanding segments

Conditioning on the given label and resampling from normalized length
preserves each observable restriction of Haar probability. By uniqueness
of disintegration it gives the original conditional kernel. Since the
resampling measure is constant along the atom, that kernel is exactly
normalized length.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower

namespace InvariantGraphs.ExampleCat.LeafLength
noncomputable section

variable {Y : Type} [mY : MeasurableSpace Y] [MeasurableEq Y] {a : X → Y}

private theorem normalized_cut (ha : Measurable a) {s U : Set X} (hs : MeasurableSet s)
    (hU : MeasurableSet[mY.comap a] U) (x : X) :
    normalized ha x (s ∩ U) = U.indicator (fun y => normalized ha y s) x := by
  have hU' := ha.comap_le U hU
  have hmem (y : X) (hy : a y = a x) : y ∈ U ↔ x ∈ U := by
    obtain ⟨V, _, rfl⟩ := hU
    simp [hy]
  rw [normalized_apply, slice_apply x (hs.inter hU')]
  by_cases hx : x ∈ U
  · have he : window a x (s ∩ U) = window a x s := by
      ext t
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(hmem _ h.2).mpr hx⟩,h.2⟩⟩
    rw [he,indicator_of_mem hx,normalized_apply,slice_apply x hs]
  · have he : window a x (s ∩ U) = ∅ :=
      eq_empty_of_forall_notMem fun _ h => hx ((hmem _ h.2).mp h.1.2)
    rw [he,measure_empty,mul_zero,indicator_of_notMem hx]

theorem restrict_preserved (ha : Measurable a) {U : Set X}
    (hU : MeasurableSet[mY.comap a] U)
    (hl : ∀ᵐ x ∂haar, 0 < len a x ∧ len a x ≠ ∞) :
    normalized ha ∘ₘ (haar.restrict U) = haar.restrict U := by
  ext s hs
  have hU' := ha.comap_le U hU
  rw [Measure.restrict_apply hs, Measure.bind_apply hs (normalized ha).aemeasurable,
    ← lintegral_indicator hU', ← average ha (hs.inter hU') hl]
  exact lintegral_congr fun x => (normalized_cut ha hs hU x).symm

theorem conditional_average (ha : Measurable a)
    (hl : ∀ᵐ x ∂haar, 0 < len a x ∧ len a x ≠ ∞) :
    ∀ᵐ x ∂haar, normalized ha ∘ₘ (law haar a x) = law haar a x := by
  let C := condExpKernel haar (mY.comap a)
  apply ae_of_ae_trim ha.comap_le
  change ⇑(normalized ha ∘ₖ C) =ᵐ[haar.trim ha.comap_le] ⇑C
  apply Kernel.ae_eq_of_compProd_eq
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht,
    ← Measure.bind_apply ht (normalized ha ∘ₖ C).aemeasurable,
    ← Measure.bind_apply ht C.aemeasurable, ← Measure.comp_assoc]
  unfold C
  rw [comp_restrict_trim ha.comap_le hs,restrict_preserved ha hs hl]

theorem conditional_length (ha : Measurable a)
    (hl : ∀ᵐ x ∂haar, 0 < len a x ∧ len a x ≠ ∞)
    (ho : ∀ᵐ x ∂haar, ∀ y : X, a y = a x → ∃ u : ℝ, E u x = y) :
    ∀ᵐ x ∂haar, law haar a x = normalized ha x := by
  filter_upwards [conditional_average ha hl,ho,ae_same_label (μ := haar) ha] with x hx hor hs
  have he : ∀ᵐ y ∂law haar a x, normalized ha y = normalized ha x := by
    filter_upwards [hs] with y hy
    obtain ⟨v,rfl⟩ := hor y hy
    exact normalized_translate ha hy
  rw [← hx]
  ext s hsm
  rw [Measure.bind_apply hsm (normalized ha).aemeasurable]
  exact (lintegral_congr_ae (he.mono fun _ h => congrArg (fun m : Measure X => m s) h)).trans
    (by rw [lintegral_const,measure_univ,mul_one])

end
end InvariantGraphs.ExampleCat.LeafLength
