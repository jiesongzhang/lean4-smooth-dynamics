import PesinBridge.BoxCoordinates
import PesinBridge.FastFubini

/-!
# One transverse comparison implies absolute continuity along fast plaques

Test a leafwise null set on compact subsets of the positive center block.
The image in plaque coordinates is null by slicing parallel to the plaques.
Slice a second time in the opposite direction and transfer transverse null
sets. The resulting ambient null set can be pulled back in the chart.
Ergodicity propagates the conclusion from the block to the whole space.
-/

open Set Filter MeasureTheory Metric
open scoped NNReal MeasureTheory
namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ}

/-- Euclidean Hausdorff volume in the dimension of the model space. -/
noncomputable abbrev modelVol (n : ℕ) : Measure E(n) :=
  μH[Module.finrank ℝ E(n)]


namespace FastBox

variable (b : FastBox μ f t k du) {x y : X} {s u : E(du)}

variable [BorelSpace X]

/-- For each fixed label, the horizontal projections of a leafwise null
test set have zero parameter volume. -/
theorem horizontal_null (hs : s ∈ b.B) {C : Set X} (hC : C ⊆ b.A)
    (hn : ∀ x, (μH[(du : ℝ)] : Measure X) (C ∩ FastLeaf f t x) = 0)
    (v : E(k-du)) :
    modelVol du (b.π '' (C ∩ b.label s ⁻¹' {v})) = 0 := by
  rcases (C ∩ b.label s ⁻¹' {v}).eq_empty_or_nonempty with h | ⟨x, hx, hxv⟩
  · simp [h]
  obtain ⟨L, hL⟩ := b.lip_π
  have hsub : C ∩ b.label s ⁻¹' {v} ⊆ C ∩ FastLeaf f t x := by
    rintro y ⟨hy, hyv⟩
    exact ⟨hy, b.leaf_of_label_eq hs (hC hx) (hC hy)
      ((show b.label s x = v from hxv).trans (show b.label s y = v from hyv).symm)⟩
  have hl := hL.mono (show C ∩ FastLeaf f t x ⊆ b.D from
    inter_subset_left.trans (hC.trans b.sub))
  have hz := hl.hausdorffMeasure_image_le (Nat.cast_nonneg du)
  rw [hn x, mul_zero] at hz
  simp only [modelVol, finrank_euclideanSpace_fin]
  exact measure_mono_null (image_mono hsub) (nonpos_iff_eq_zero.mp hz)

variable [CompactSpace X] [IsFiniteMeasure μ]

/-- Comparison on almost all transverse slices is enough on one box. -/
theorem fastFubini_restrict (hs : s ∈ b.B)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure X))
    (h : SliceTransfer (modelVol du) (modelVol (k-du)) b.A b.π b.ρ (b.label s)) :
    FastFubini (μ.restrict b.A) f t du := by
  intro Z hZ hn
  rw [Measure.restrict_apply hZ]
  by_contra hp
  obtain ⟨C, hC, hcc, hpos⟩ := (hZ.inter b.compactA.measurableSet).exists_lt_isCompact
    (pos_iff_ne_zero.mpr hp)
  have hc : C ⊆ b.A := hC.trans inter_subset_right
  have hz := h.prod_null b.cont_π b.cont_ρ (b.cont_label hs) hcc hc
    (b.horizontal_null hs hc fun x => measure_mono_null
      (inter_subset_inter (hC.trans inter_subset_left) Subset.rfl) (hn x))
  obtain ⟨J, hJ⟩ := b.lower
  exact hpos.ne' (null_of_chart_prod_null b.dim hvol
    (fun x hx y hy => hJ x (b.sub (hc hx)) y (b.sub (hc hy))) hz)

/-- No global product disintegration is required. -/
theorem fastFubini_of_transfer (he : Ergodic f μ) (hi : Measurable f.symm)
    {L : ℝ≥0} (hl : LipschitzWith L f) (hvol : μ ≪ (μH[(k : ℝ)] : Measure X))
    (hs : s ∈ b.B)
    (h : SliceTransfer (modelVol du) (modelVol (k-du)) b.A b.π b.ρ (b.label s)) :
    FastFubini μ f t du := by
  apply (b.fastFubini_restrict hs hvol h).of_overlap he hi hl
  rintro ⟨S, hS, hnull, hfull⟩
  rw [Measure.restrict_apply hS] at hnull
  have hsub : b.A ⊆ S ∩ b.A ∪ Sᶜ := fun x hx => by
    by_cases h : x ∈ S
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr h
  exact b.pos.ne' (measure_mono_null hsub (measure_union_null hnull hfull))

end FastBox

end InvariantGraphs
