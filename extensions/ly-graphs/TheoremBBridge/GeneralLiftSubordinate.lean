import TheoremBBridge.GeneralLiftIntrinsic
import TheoremBBridge.GraphLabels

/-!
# Partition comparison on a common conull set

The base label need not satisfy literal containment everywhere.
Marking the complement of a full invariant core permits the use of
the Borel coding argument. Restoring the original label leaves the
conditional laws and the lifted atoms unchanged on that core.
-/

open MeasureTheory MeasurableSpace Filter Set InvariantGraphs
open SmoothDynamics.ConditionalPlaques
open scoped NNReal

namespace LedrappierYoung

variable {M N Y B : Type} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [MetricSpace N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure M} [IsProbabilityMeasure μ] {ν : Measure N} [IsProbabilityMeasure ν]
    {b : M → Y} {c : N → B} {f : M ≃ᵐ M} {F : N ≃ᵐ N} {proj : N → M}
    {t a h g : ℝ} {K : ℝ≥0}

/-- Every increasing subordinate label has a measurable increasing
lift with the prescribed atoms and equality criterion. -/
theorem compare_subordinate_lift
    (hp : MeasurePreserving proj ν μ) (hf : MeasurePreserving f μ μ)
    (hF : MeasurePreserving F ν ν) (hi : Continuous F.symm)
    (hl : LipschitzWith K proj) (hfac : Function.Semiconj proj F f) (ht : 0 < t)
    (hb : CutEntropy μ f t a h) (hu : CutEntropy ν F t a g)
    (hbij : ∀ᵐ z ∂ν, BijOn proj (FastLeaf F.toEquiv t z) (FastLeaf f.toEquiv t (proj z)))
    (htube : ∀ᵐ z ∂ν, ∀ R : ℝ, Tube F.toEquiv t R z ⊆ FastLeaf F.toEquiv t z)
    (G : IncreasingSubordinate μ f.toEquiv t b) :
    g ≤ h ∧ ∃ (D : Type) (_ : MeasurableSpace D) (_ : StandardBorelSpace D) (d : N → D),
      FastRefinement ν F.toEquiv F.toEquiv t id (b ∘ proj) d ∧
      IncreasingSubordinate ν F.toEquiv t d ∧ FiniteStep ν F.toEquiv d ∧
      stepRate ν F.toEquiv d = g ∧
      (g = h ↔ ∀ᵐ z ∂ν, (law ν d z).map proj = law μ b (proj z)) := by
  obtain ⟨c, hc, hinc, hs, hin, hlaw, href, E, hE, he⟩ := literal_label hf G
  obtain ⟨hle, D, mD, hD, d, hd, hrel, hfin, hrate, hiff⟩ :=
    conditional_invariance_at_cut hp hf hF hi hl hfac ht hb hu hbij hc hinc hs hin
  refine ⟨hle, D, mD, hD, d, ?_, ⟨hd.meas, hd.increasing, hrel.subordinate htube⟩,
    hfin, hrate, hiff.trans ?_⟩
  · refine ⟨hd.meas, le_trans ?_ hd.refines, hd.increasing, ?_⟩
    · rw [← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono href
    · obtain ⟨Z, hZ, hz⟩ := hd.atoms
      refine ⟨Z ∩ proj ⁻¹' E, hZ.and (hp.quasiMeasurePreserving.ae hE), ?_⟩
      intro z h₁ w h₂
      exact (hz z h₁.1 w h₂.1).trans (and_congr_left' (he _ h₁.2 _ h₂.2))
  · apply eventually_congr
    filter_upwards [hp.quasiMeasurePreserving.ae hlaw] with z hz
    rw [hz]

end LedrappierYoung
