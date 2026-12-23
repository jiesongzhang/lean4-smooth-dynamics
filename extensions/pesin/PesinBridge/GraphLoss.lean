import PesinBridge.FiniteRate
import PesinBridge.FastGeneration
import PesinBridge.GraphEntropy
import PesinBridge.LiftEntropy

/-!
# Comparing graph and base entropy on actual increasing labels

The finite-observation bound is imposed only on the base. Both
generation statements, the upper bound on the graph, and the
conditional law criterion are consequences.
-/

open Filter MeasureTheory MeasurableSpace Set
open SmoothDynamics.ConditionalPlaques

namespace InvariantGraphs

variable {M N Y B : Type} [MetricSpace M] [MetricSpace N]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure M} [IsProbabilityMeasure μ] {a : M → Y} {b : M → B}
    {f : M ≃ M} {F : N ≃ N} {t : ℝ} {φ : M → N} {proj : N → M}

omit [MetricSpace M] [IsProbabilityMeasure μ] [BorelSpace M] [CompactSpace M] [StandardBorelSpace B] in
theorem NameGenerates.of_refinement (h : NameGenerates μ f a)
    (href : mY.comap a ≤ mB.comap b) : NameGenerates μ f b := by
  obtain ⟨Z, hZ, hz, hi⟩ := h
  have ha : Measurable[mB.comap b] a := measurable_iff_comap_le.mpr href
  refine ⟨Z, hZ, hz, ?_⟩
  intro x hx y hy he
  exact hi hx hy (funext fun n => ha.factorsThrough (congrFun he n))

/-- The nonnegative loss refers to the displayed pair of labels. -/
noncomputable def labelLoss (μ : Measure M) [IsProbabilityMeasure μ]
    (ν : Measure N) [IsProbabilityMeasure ν] (f : M ≃ M) (F : N ≃ N)
    (a : M → Y) (c : N → B) : ℝ := stepRate μ f a - stepRate ν F c

/-- Two increasing generators, their Shannon suprema, and the
characterization of equality by projected graph conditionals. -/
structure GraphComparison (μ : Measure M) [IsProbabilityMeasure μ]
    (ν : Measure N) [IsProbabilityMeasure ν] (f : M ≃ M) (F : N ≃ N)
    (proj : N → M) (φ : M → N) (t : ℝ) (a : M → Y) (c : N → B) : Prop where
  measured : Measurable c
  increasing : mB.comap c ≤ (mB.comap c).comap F
  baseGenerates : NameGenerates μ f a
  graphGenerates : NameGenerates ν F c
  baseFinite : FiniteStep μ f a
  graphFinite : FiniteStep ν F c
  baseRate : IsLUB (finiteRates μ f a) (stepRate μ f a)
  graphRate : IsLUB (finiteRates ν F c) (stepRate ν F c)
  nonneg : 0 ≤ labelLoss μ ν f F a c
  projected : labelLoss μ ν f F a c = 0 ↔
    ∀ᵐ x ∂μ, (law ν c (φ x)).map proj = law μ a x
  conditional : labelLoss μ ν f F a c = 0 ↔
    ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ a x, φ y ∈ FastLeaf F t (φ x)

theorem FastRefinement.comparison [IsProbabilityMeasure (μ.map φ)]
    (h : FastRefinement μ f F t φ a b) (hf : MeasurePreserving f μ μ)
    (hi : Measurable f.symm) (hF : Measurable F) (hp : Measurable proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) (hfac : Function.Semiconj proj F f)
    (hφ : Function.Semiconj φ f F) (ht : 0 < t)
    (ha : Measurable a) (hinc : mY.comap a ≤ (mY.comap a).comap f)
    (hsub : ∀ᵐ x ∂μ, ∀ y, a y = a x → y ∈ FastLeaf f t x)
    (hbound : BddAbove (finiteRates μ f a)) :
    GraphComparison μ (μ.map φ) f F proj φ t a (b ∘ proj) := by
  have hgen := nameGenerates_of_fast hf hi ha hinc ht hsub
  have hfin := (finiteStep_iff_bddAbove hf.measurable ha).mpr hbound
  obtain ⟨hfb, hle, hiff, hpair⟩ := h.conditional_invariance hf hφ ha hinc hgen hfin
  have hfg := (graph_finiteStep_iff h.meas hp hm hid hf.measurable hfac).mp hfb
  have he := graph_stepRate (μ := μ) h.meas hp hm hid hf.measurable hfac
  have hz : labelLoss μ (μ.map φ) f F a (b ∘ proj) = 0 ↔ stepRate μ f b = stepRate μ f a := by
    rw [labelLoss, ← he, sub_eq_zero, eq_comm]
  refine ⟨h.meas.comp hp, graph_increasing hfac h.increasing, hgen,
    graph_nameGenerates hp hm hid hfac (hgen.of_refinement h.refines),
    hfin, hfg, hfin.isLUB hf.measurable ha, hfg.isLUB hF (h.meas.comp hp),
    sub_nonneg.mpr (he.symm.trans_le hle), hz.trans (hiff.trans ?_), hz.trans hpair⟩
  have hproj := graph_ae_law (μ := μ) h.meas hp hm hid
  constructor
  · intro h'
    filter_upwards [hproj, h'] with x hx hy using hx.trans hy
  · intro h'
    filter_upwards [hproj, h'] with x hx hy using hx.symm.trans hy

end InvariantGraphs
