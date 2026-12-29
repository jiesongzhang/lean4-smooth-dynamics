import TheoremBBridge.SlopeConstruct

/-!
# Oscillation from the line fields alone in a fixed trivialization

No simultaneous basis occurs in the statement. The backwards block,
the observable and the two limiting rates are all attached directly
to the invariant lines. Only the fast line needs an arc parameter.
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

theorem ae_observation (he : Ergodic f μ) (hf : ContMDiff I(3) I(3) 2 f)
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (hct : lineExponent 3 μ f (L 1) < t) (hta : t < lineExponent 3 μ f (L 2))
    (C : ArcParameter f.toHomeomorph.toEquiv arc) (h : UnitSpeed 3 C (L 2))
    (B : BackwardBlock f.toHomeomorph.toEquiv (lineExpansion 3 f (L 1)) G)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2)) (hG : MeasurableSet G)
    (patch : CenterArc.Patch μ f.toHomeomorph.toEquiv arc (Q.observation (hL 1)) G Y) :
    ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toHomeomorph.toEquiv t
      (Q.observation (hL 1)) x r) / Real.log r) (𝓝[>] 0)
      (𝓝 (1 - lineExponent 3 μ f (L 1) / lineExponent 3 μ f (L 2))) := by
  obtain ⟨E,⟨P⟩⟩ := Q.exists_lineFrame hL hs (fun x => (hu x).le) hsep
  have heq : direction E = Q.observation (hL 1) := P.direction_eq
  rw [← heq] at patch ⊢
  have B' : BackwardBlock f.toHomeomorph.toEquiv (fun y => |P.factor y 1|) G := by
    rw [show (fun y => |P.factor y 1|) = lineExpansion 3 f (L 1) from funext fun y => P.abs_factor y 1]
    exact B
  exact P.ae_direction he hf hu hsep (hc.trans hct) hct hta C h B' hc harc hG patch

end SmoothFrame

end LedrappierYoung.StrongArc
