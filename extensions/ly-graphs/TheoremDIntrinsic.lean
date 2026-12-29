import CenterIntrinsic
import TheoremBBridge.VerticalArc
import TheoremBBridge.VerticalMap

/-!
# Center graph dimension in terms of Pesin partial entropy

The graph and projective dynamics are constructed from the invariant
line and the derivative. The fastest partial entropy is expressed
through all increasing subordinate partitions for each cutoff between
the two fastest graph exponents.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking
open ProjectiveBundle

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    [MetricSpace N] [ChartedSpace E(5) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) ∞ N]
    [RiemannianBundle TX(5,N)] [IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)]
    [IsRiemannianManifold I(5) N]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {μ : Measure M} [IsProbabilityMeasure μ] {β t : ℝ}

open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc

/-- Every cut between the two largest graph rates gives the same
entropy, with the same strict dimension formula. -/
def IntrinsicCenterLaw {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [CompactSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] (F : Z ≃ Z) (a c : ℝ) : Prop :=
  ∃ h, (∀ t ∈ Ioo (a-c) a, HasFastEntropy ν F t h) ∧
    (∀ t ∈ Ioo c (a-c), HasFastEntropy ν F t a) ∧
    let D := 3 + ((a-c)⁻¹ - a⁻¹) * (a-h)
    c ≤ h ∧ h < a ∧ Exact ν D ∧ 3 < D ∧ D ≤ 3 + c/a ∧ (D = 3 + c/a ↔ h = c)

namespace ProjectiveModel

variable [ConnectedSpace N]
    {U C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

set_option maxHeartbeats 1700000 in
theorem intrinsic_of_chart
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (hf : ChartHolder 5 (P.one.diffeo f) β) (hb' : β ≤ 1)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U) :
    let φ := graph (f := f.toEquiv) J hC
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) hC).measurable.aemeasurable).mpr inferInstance
    let a := lineExponent 3 μ f U
    let c := lineExponent 3 μ f C
    let T := P.one.diffeo f
    CenterResult (μ.map φ) T.toHomeomorph.toMeasurableEquiv a c →
    ENNReal.ofReal 3 < lowerHD (μ.map φ) →
    IntrinsicCenterLaw (μ.map φ) T.toEquiv a c := by
  intro φ a c T H hg
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff
      (P.bundle.graph_continuous (f := f.toEquiv) hC).measurable.aemeasurable).mpr inferInstance
  obtain ⟨g,hg₀,hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(5) TX(5,N) := ⟨g,hg₀.continuous,hg'⟩
  have hac : lineExponent 3 μ f C < lineExponent 3 μ f U := by linarith
  obtain ⟨heT, _, _, _, _, hr⟩ := P.bundle.center_volume (T := T.toHomeomorph.toMeasurableEquiv)
    (C1PlusHolderDiffeo.ofContMDiffTwo f) he hv hU hC hc hac
    T.contMDiff T.symm.contMDiff P.one.projection (P.one.diffeo_action f)
  obtain ⟨h, hlaw, h₁, h₂⟩ := CenterResult.intrinsic (a := a) (c := c) (b := a+2*c)
    (pesin_of_chart (P.one.diffeo f) hf hb') heT hc ha (by linarith only [show 0 < c from hc]) hr H
  obtain ⟨hl, _, hd, hlow, hu, hiff, heq, hgain⟩ := hlaw
  have hlt := hgain.mp hg
  exact ⟨h, h₁, h₂, hl, hlt, hd, lt_of_le_of_ne hlow
    (fun hh => hlt.ne (heq.mp hh.symm)), hu, hiff⟩

set_option maxHeartbeats 1700000 in
theorem intrinsic_of_strict
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (hf : IsContMDiffHolder I(3) I(3) 2 β f) (hb : 0 < β) (hb' : β ≤ 1)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U) :
    let φ := graph (f := f.toEquiv) J hC
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) hC).measurable.aemeasurable).mpr inferInstance
    let a := lineExponent 3 μ f U
    let c := lineExponent 3 μ f C
    let T := P.one.diffeo f
    CenterResult (μ.map φ) T.toHomeomorph.toMeasurableEquiv a c →
    ENNReal.ofReal 3 < lowerHD (μ.map φ) →
    IntrinsicCenterLaw (μ.map φ) T.toEquiv a c := by
  exact P.intrinsic_of_chart f (P.chart_holder f hf hb hb') hb' he hv hU hC hc ha

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : SmoothFrame 3 M W} {A : M → H ≃L[ℝ] W}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

variable [FiniteDimensional ℝ W] {arc : M → ℝ → M} {G : Set M}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 2200000 in
/-- Positive center case of Theorem D. The graph, lift, spectrum, angle
comparison and choice of threshold for strict gain are all constructed. -/
theorem theoremD_intrinsic
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (hf : IsContMDiffHolder I(3) I(3) 2 β f) (hb : 0 < β) (hb' : β ≤ 1)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (R : LineFrame Q (C1PlusHolderDiffeo.ofContMDiffTwo f) A L)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (ha : 2 * lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2))
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (C : ArcParameter f.toEquiv arc) (h : UnitSpeed 3 C (L 2))
    (B : BackwardBlock f.toEquiv (lineExpansion 3 f (L 1)) G)
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2)) (hG : MeasurableSet G)
    (patch : CenterArc.Patch μ f.toEquiv arc (direction A) G Y) :
    let φ := graph (f := f.toEquiv) J (R.lines 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (R.lines 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := lineExponent 3 μ f (L 2)
    let c := lineExponent 3 μ f (L 1)
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      (∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcOsc f.toEquiv t (direction A) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a))) ∧
      StrictCenterResult (μ.map φ) (P.one.diffeo f).toHomeomorph.toMeasurableEquiv a c ∧
      IntrinsicCenterLaw (μ.map φ) (P.one.diffeo f).toEquiv a c := by
  obtain ⟨gain, box, osc, strict⟩ := P.theoremD f hf hb hb' he hv R hc ha hu hsep C h B harc hG patch
  exact ⟨gain, box, osc, strict,
    P.intrinsic_of_strict f hf hb hb' he hv (R.lines 2) (R.lines 1) hc ha strict.1 gain⟩

end ProjectiveModel
end
end LedrappierYoung.Vertical
