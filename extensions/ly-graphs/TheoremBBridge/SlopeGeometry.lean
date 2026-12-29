import TheoremBBridge.SlopeIntrinsic
import TheoremBBridge.SlopeArcSpeed

/-!
# Intrinsic oscillation on embedded strong arcs

The quantitative one-step assumptions are the inequalities between
line expansions. Only the set containment of the inverse image of
the arcs is required of their interaction with the dynamics.
-/

open Set Filter MeasureTheory Manifold Bundle InvariantGraphs TopologicalSpace
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open InvariantGraphs.DOscillation RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M W : Type} [MetricSpace M] [ChartedSpace V(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}

namespace SmoothFrame

variable [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsRiemannianManifold I(3) M] [IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)]
    [FiniteDimensional ℝ W] {μ : Measure M} [IsProbabilityMeasure μ]
    (Q : SmoothFrame 3 M W) {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {arc : M → ℝ → M} {t : ℝ} {G : Set M}

theorem ae_oscillation_of_arcs (he : Ergodic f μ) (hf : ContMDiff I(3) I(3) 2 f)
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (hct : lineExponent 3 μ f (L 1) < t) (hta : t < lineExponent 3 μ f (L 2))
    (D : StrongArcs 3 f arc (L 2))
    (B : BackwardBlock f.toHomeomorph.toEquiv (lineExpansion 3 f (L 1)) G)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2)) (hG : MeasurableSet G)
    (patch : CenterArc.Patch μ f.toHomeomorph.toEquiv arc (Q.observation (hL 1)) G Y) :
    ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toHomeomorph.toEquiv t
      (Q.observation (hL 1)) x r) / Real.log r) (𝓝[>] 0)
      (𝓝 (1 - lineExponent 3 μ f (L 1) / lineExponent 3 μ f (L 2))) := by
  exact Q.ae_observation he hf hL hs hu hsep hct hta D.parameter
    (D.unitSpeed (hL 2) (fun x => (hu x).le)) B hc harc hG patch

end SmoothFrame

end LedrappierYoung.StrongArc
