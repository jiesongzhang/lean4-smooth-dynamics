import TheoremBGeneral
import TheoremBBridge.FastEntropy
import PesinBridge.PartialEntropy

/-!
# Identifying label entropies and intrinsic entropy at a fast cutoff

A tangent flag indexed by an exponent and a label defined by a
strictly smaller cutoff use different subordination tests. The
overlap argument works for both even when one label contains only
the intersection of the fast set with a weighted tube.
-/

open MeasureTheory MeasurableSpace Filter Set
open InvariantGraphs SmoothDynamics.FastLeaves
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalCylinder
open scoped NNReal

namespace InvariantGraphs

section Information

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ X} {L : Label X} {h : ℝ}

/-- The supremum over finite measurable partitions gives the
integrable one-step information in the conditional cylinder model. -/
theorem ObservationData.pesin_step (H : ObservationData μ f L h)
    (hf : Measurable f) : FiniteStep μ f L.l ∧ stepRate μ f L.l = h := by
  obtain ⟨hp, hi, he⟩ := H.step.information L.le (L.meas.comp hf) comap_comp.symm
  refine ⟨⟨hp, hi.neg⟩, ?_⟩
  rw [stepRate, integral_neg]
  exact (congrArg Neg.neg he).trans (neg_neg _)

end Information

variable {X : Type} [MetricSpace X] [mX : MeasurableSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ}
    {Y : Type} [mY : MeasurableSpace Y] {a : X → Y}

/-- A label whose atom lies in the fast set and contains a relative
tube neighborhood there. Both conditions are modulo a common null set. -/
def RelativeFastLabel (μ : Measure X) (f : X ≃ X) (t : ℝ) (a : X → Y) : Prop :=
  ∃ S : Set X, (∀ᵐ x ∂μ, x ∈ S) ∧ ∀ᵐ x ∂μ,
    (∀ y ∈ S, a y = a x → y ∈ leaf f t x) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, y ∈ leaf f t x → y ∈ Tube f t r x → a y = a x

omit mY in
theorem SubordinateMod.relativeFast (H : SubordinateMod μ f t a) :
    RelativeFastLabel μ f t a := by
  obtain ⟨W, _, hW, hw⟩ := H
  refine ⟨W, hW, ?_⟩
  filter_upwards [hw] with x hx
  obtain ⟨h, r, hr, hr'⟩ := hx
  exact ⟨fun y hy he => (fastLeaf_eq f t x) ▸ h y hy he, r, hr,
    fun y hy _ ht => hr' ⟨ht, hy⟩⟩

end InvariantGraphs

namespace LedrappierYoung

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ᵐ X}
    {a : X → Y} {t χ h : ℝ} {k : ℕ} {lam : Fin k → ℝ}

/-- Equality of the two definitions for any such increasing label. -/
theorem FastEntropy.step_at_cut (H : FastEntropy μ f χ h)
    (S : LeafSpectrum μ f.toEquiv (range lam))
    (hf : MeasurePreserving f μ μ) (hi : Continuous f.symm)
    (ht : 0 < t) (hg : IsLeast (range lam ∩ Ici t) χ) (hχ : t < χ)
    (ha : Measurable a) (hinc : mY.comap a ≤ (mY.comap a).comap f)
    (hb : RelativeFastLabel μ f.toEquiv t a) :
    FiniteStep μ f.toEquiv a ∧ stepRate μ f.toEquiv a = h := by
  obtain ⟨L, hL, he⟩ := H
  obtain ⟨hfin, hh⟩ := ObservationData.pesin_step (f := f.toEquiv) he hf.measurable
  obtain ⟨U, hU, hl⟩ := hL.local_leaf hχ
  obtain ⟨V, b, hV, _, hb', hs, _⟩ := hL
  obtain ⟨W, hW, hw⟩ := hb
  let A : Label X := ⟨Y, mY, inferInstance, a, ha⟩
  have hid : Function.Semiconj id f.toEquiv f.toEquiv := fun _ => rfl
  rw [← hh]
  refine stepRate_of_overlap hf L.meas ha he.inc hinc ?_ ?_ hfin
  · refine FastProjection.observed_of_leaf_inclusion (A := L) (B := A)
      (r := t) (t := t) (MeasurePreserving.id μ) hid LipschitzWith.id hi hU hW hl
      (.of_forall fun _ => Subset.rfl) ?_
    filter_upwards [hw] with x hx
    obtain ⟨r, hr, h⟩ := hx.2
    exact ⟨r, hr, fun y hy he' ht' => (h y hy he' ht').symm⟩
  · refine FastProjection.observed_of_leaf_inclusion (A := A) (B := L)
      (MeasurePreserving.id μ) hid LipschitzWith.id hi hW hV ?_
      (S.improve t b χ ht hg hχ hb') ?_
    · exact hw.mono fun _ hx => ⟨1, zero_lt_one, fun y hy _ h => hx.1 y hy h.symm⟩
    · filter_upwards [hs] with x hx
      obtain ⟨r, hr, h, _⟩ := hx
      refine ⟨r, hr, fun y hy hleaf htube => h y hy hleaf fun n => ?_⟩
      rw [scale, mul_comm (n : ℝ)]
      exact htube n

/-- Equality of the partial entropy used in the tangent flag with
the fast-cut entropy, as soon as a subordinate label exists. -/
theorem FastEntropy.intrinsic (H : FastEntropy μ f χ h)
    (S : LeafSpectrum μ f.toEquiv (range lam))
    (hf : MeasurePreserving f μ μ) (hi : Continuous f.symm)
    (ht : 0 < t) (hg : IsLeast (range lam ∩ Ici t) χ) (hχ : t < χ)
    (ha : IncreasingSubordinate μ f.toEquiv t a) :
    HasFastEntropy μ f.toEquiv t h := by
  obtain ⟨hfin, hh⟩ := H.step_at_cut S hf hi ht hg hχ ha.meas ha.increasing ha.sub.relativeFast
  rw [← hh]
  exact ha.entropy hf hi ht hfin

end LedrappierYoung
