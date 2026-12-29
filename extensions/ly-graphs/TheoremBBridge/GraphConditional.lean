import TheoremBBridge.MeasurableLift
import TheoremBBridge.EqualCut

/-!
# A measurable graph at a cut of equal partial entropy

The lifted partition is made from the base label and the conditional
probability transported along the unique lift. The comparison gives
an identity of probabilities, hence equality of the section and the
lift at conditional-almost every point. No support, smooth volume or
continuity hypothesis on the section is used.
-/

open MeasureTheory MeasurableSpace Set Filter
open SmoothDynamics.ConditionalPlaques
open InvariantGraphs
open scoped NNReal

namespace LedrappierYoung

variable {X Y A : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [mA : MeasurableSpace A] [StandardBorelSpace A]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ᵐ X} {F : Y ≃ᵐ Y}
    {proj : Y → X} {φ : X → Y} {K : ℝ≥0} {t a h g : ℝ} {b : X → A}

/-- Conditional invariance at the given base partition, with the
converse and the inequality between partial entropies. -/
theorem comparison_of_section [IsProbabilityMeasure (μ.map φ)]
    (hf : MeasurePreserving f μ μ) (hi : Continuous F.symm)
    (hl : LipschitzWith K proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) (hfac : Function.Semiconj proj F f)
    (he : Function.Semiconj φ f F) (ht : 0 < t)
    (hb : CutEntropy μ f t a h) (hu : CutEntropy (μ.map φ) F t a g)
    (hbij : ∀ᵐ x ∂μ, BijOn proj (FastLeaf F.toEquiv t (φ x)) (FastLeaf f.toEquiv t x))
    (hm' : Measurable b) (hinc : mA.comap b ≤ (mA.comap b).comap f)
    (hs : ∀ᵐ x ∂μ, ∀ y, b y = b x → y ∈ FastLeaf f.toEquiv t x)
    (hin : ∃ U : Set X, (∀ᵐ x ∂μ, x ∈ U) ∧
      ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f.toEquiv t r x ∩ U ⊆ {y | b y = b x}) :
    g ≤ h ∧ (g = h ↔ ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ b x, φ y ∈ FastLeaf F.toEquiv t (φ x)) ∧
      ∃ (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B) (c : Y → B),
        GraphComparison μ (μ.map φ) f.toEquiv F.toEquiv proj φ t b c ∧
        RelativeFastLabel (μ.map φ) F.toEquiv t c ∧
        (g = h ↔ ∀ᵐ x ∂μ, (law (μ.map φ) c (φ x)).map proj = law μ b x) := by
  obtain ⟨B, mB, hB, c, Z, hc, href, hci, hZ, hcode⟩ :=
    exists_increasing_lift_label (f := f.toEquiv) (F := F.toEquiv) hl.continuous hm hi
      f.symm.measurable hf he hbij hm' hs hinc
  have H : FastRefinement μ f.toEquiv F.toEquiv t φ b c := ⟨hc, href, hci, Z, hZ, hcode⟩
  have hp := hl.continuous.measurable
  have hsub : RelativeFastLabel μ f.toEquiv t b := by
    obtain ⟨U, hU, hu'⟩ := hin
    refine ⟨U, hU, ?_⟩
    filter_upwards [hs, hu'] with x hx hx'
    obtain ⟨r, hr, hy⟩ := hx'
    refine ⟨fun y _ heq => ?_, r, hr, fun y hy' _ hyt => hy ⟨hyt, hy'⟩⟩
    rw [← fastLeaf_eq]
    exact hx y heq
  obtain ⟨hfin, h₁⟩ := hb.2 hm' hinc hsub
  have hrel := H.relative_graph hl hm hid hfac hin
  have hg := H.comparison hf f.symm.measurable F.measurable hp hm hid hfac he ht hm' hinc hs
    ((finiteStep_iff_bddAbove hf.measurable hm').mp hfin)
  have h₂ := (hu.2 hg.measured hg.increasing hrel).2
  have heq : labelLoss μ (μ.map φ) f.toEquiv F.toEquiv b (c ∘ proj) = h - g := by
    rw [labelLoss, h₁, h₂]
  have iff' := hg.conditional
  have hlaw := hg.projected
  rw [heq, sub_eq_zero, eq_comm] at iff' hlaw
  exact ⟨sub_nonneg.mp (heq ▸ hg.nonneg), iff', B, mB, hB, c ∘ proj, hg, hrel, hlaw⟩

end LedrappierYoung
