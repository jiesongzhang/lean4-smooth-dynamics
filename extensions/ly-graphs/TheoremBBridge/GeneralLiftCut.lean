import TheoremBBridge.GeneralLiftLabel
import TheoremBBridge.EqualCut
import PesinBridge.FastGeneration

/-!
# Conditional invariance on an arbitrary invariant lift

At a common fast cut the conditional law on a lifted atom projects to
the base conditional law exactly in the equality case. The extension
may have nontrivial conditional measures on the fibers of the factor.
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

/-- The base label need only be literally contained in fast leaves
at almost all centers. An inner tube is needed only modulo a null set. -/
theorem conditional_invariance_at_cut
    (hp : MeasurePreserving proj ν μ) (hf : MeasurePreserving f μ μ)
    (hF : MeasurePreserving F ν ν) (hi : Continuous F.symm)
    (hl : LipschitzWith K proj) (hfac : Function.Semiconj proj F f) (ht : 0 < t)
    (hb : CutEntropy μ f t a h) (hu : CutEntropy ν F t a g)
    (hbij : ∀ᵐ z ∂ν, BijOn proj (FastLeaf F.toEquiv t z) (FastLeaf f.toEquiv t (proj z)))
    (hm : Measurable b) (hinc : mY.comap b ≤ (mY.comap b).comap f)
    (hs : ∀ᵐ x ∂μ, ∀ y, b y = b x → y ∈ FastLeaf f.toEquiv t x)
    (hin : ∃ U : Set M, (∀ᵐ x ∂μ, x ∈ U) ∧
      ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ Tube f.toEquiv t r x ∩ U ⊆ {y | b y = b x}) :
    g ≤ h ∧ ∃ (D : Type) (_ : MeasurableSpace D) (_ : StandardBorelSpace D) (d : N → D),
      FastRefinement ν F.toEquiv F.toEquiv t id (b ∘ proj) d ∧
      RelativeFastLabel ν F.toEquiv t d ∧ FiniteStep ν F.toEquiv d ∧
      stepRate ν F.toEquiv d = g ∧
      (g = h ↔ ∀ᵐ z ∂ν, (law ν d z).map proj = law μ b (proj z)) := by
  obtain ⟨D, mD, hD, d, hd⟩ := exists_fast_refinement (F := F.toEquiv) (f := f.toEquiv)
    hp hl.continuous hi hF hfac hbij hm hs hinc
  have hrel := hd.relative_factor hp hl (f := f.toEquiv) hfac hin
  have hsub : RelativeFastLabel μ f.toEquiv t b := by
    obtain ⟨U, hU, hu'⟩ := hin
    refine ⟨U, hU, ?_⟩
    filter_upwards [hs, hu'] with x hx hx'
    obtain ⟨r, hr, hy⟩ := hx'
    refine ⟨fun y _ heq => ?_, r, hr, fun y hy' _ hyt => hy ⟨hyt, hy'⟩⟩
    rw [← fastLeaf_eq]
    exact hx y heq
  obtain ⟨hfin, hstep⟩ := hb.2 hm hinc hsub
  have hgen := nameGenerates_of_fast (f := f.toEquiv) hf f.symm.measurable hm hinc ht hs
  have hrate := (hu.2 hd.meas hd.increasing hrel).2
  obtain ⟨hdf, hle, hiff⟩ := conditional_invariance_of_factor (F := F.toEquiv)
    (f := f.toEquiv) hp f.measurable hF hfac hm hinc hgen hfin hd.meas hd.increasing
      hd.refines (hd.cylinders hF fun _ => rfl)
  rw [hrate, hstep] at hle hiff
  exact ⟨hle, D, mD, hD, d, hd, hrel, hdf, hrate, hiff⟩

end LedrappierYoung
