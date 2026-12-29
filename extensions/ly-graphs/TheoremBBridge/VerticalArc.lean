import TheoremBBridge.VerticalOscillation
import TheoremBBridge.SlopeCanonical

/-!
# The strict center formula with the projectivized derivative

One smooth local model of the bundle and geometric data on the base
suffice. The unoriented center observation is the antipodal pair in
the given smooth frame. Its exponent is computed at every fast cut
between the two positive base exponents.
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

namespace ProjectiveModel

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : SmoothFrame 3 M W} {A : M → H ≃L[ℝ] W}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

variable [FiniteDimensional ℝ W] {arc : M → ℝ → M} {G : Set M}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 2200000 in
/-- Positive center case of Theorem D. The graph, lift, spectrum, angle
comparison and choice of threshold for strict gain are all constructed. -/
theorem theoremD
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
      StrictCenterResult (μ.map φ) (P.one.diffeo f).toHomeomorph.toMeasurableEquiv a c := by
  let a := lineExponent 3 μ f (L 2)
  let c := lineExponent 3 μ f (L 1)
  have hfac : (fun y => |R.factor y 1|) = lineExpansion 3 f (L 1) :=
    funext fun y => R.abs_factor y 1
  have hbck : BackwardBlock f.toEquiv (fun y => |R.factor y 1|) G := hfac.symm ▸ B
  have hlim (t : ℝ) (ht : c < t) (hta : t < a) :
      ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toEquiv t (direction A) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a)) :=
    R.ae_direction he f.contMDiff hu hsep (hc.trans ht) ht hta C h hbck hc harc hG patch
  have ht : a-c < a-c/2 := by linarith only [show 0 < c from hc]
  have hta : a-c/2 < a := by linarith only [show 0 < c from hc]
  have hct : c < a-c/2 := by linarith only [ht, show 2*c < a from ha]
  obtain ⟨gain, box, strict⟩ := P.strict_of_oscillation f hf hb hb' he hv R hc ha ht hta
    (AngleComparison.canonical A) (hlim _ hct hta)
  exact ⟨gain, box, hlim, strict⟩

end ProjectiveModel
end
end LedrappierYoung.Vertical
