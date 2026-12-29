import TheoremBBridge.SlopeWindowCreate
import TheoremBBridge.VerticalWindow

/-!
# Theorem D under a derivative perturbation of the linear model

A single neighbourhood works for both signs of the centre exponent.
The three continuous invariant line fields, their labelling, the pointwise
expansion inequalities and the two strict integrated gaps are all conclusions.
No invariant measure is used in constructing the lines.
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
    (Q : SmoothFrame 3 M W)
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

variable [FiniteDimensional ℝ W] {arc : M → ℝ → M}
    {z : W →L[ℝ] ℝ}

open LedrappierYoung.StrongArc.Cone

set_option maxHeartbeats 1400000

/-- For the dual coordinates of the model, a local graph disk at
positive outer measure suffices for the relevant sign. -/
theorem theoremD_automatic
    (P : ProjectiveModel 5 3 2 proj J) (b : Coeff ≃L[ℝ] W)
    (A : W →L[ℝ] W) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) :
    ∃ ε > 0, ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      ∃ (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L ∧
          (Ergodic f μ → μ ≪ (μH[(3 : ℝ)] : Measure M) →
            P.GraphConclusion Q μ f hL b) := by
  obtain ⟨η,hη,h⟩ := P.theoremD_graph_window Q b A r hA hu hs hc hf
  obtain ⟨ε,hε,hl⟩ := Q.exists_split b A r hA hu hs hc hf hη
  refine ⟨min ε η,lt_min hε hη,?_⟩
  intro f hD
  obtain ⟨L,hL,hE,hw⟩ := hl f (fun x => (lt_min_iff.mp (hD x)).1)
  exact ⟨L,hL,fun μ _ => ⟨hw μ,h f hL (fun x => (lt_min_iff.mp (hD x)).2) hE μ⟩⟩

/-- For any transverse height on the model, it suffices to supply
a local immersed disk at positive outer measure for the relevant sign. -/
theorem theoremD_automatic_immersed
    (P : ProjectiveModel 5 3 2 proj J) (b : Coeff ≃L[ℝ] W)
    (A : W →L[ℝ] W) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|)
    (z : W →L[ℝ] ℝ) (hz : z (column b 1) ≠ 0) :
    ∃ ε > 0, ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      ∃ (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L ∧
          (Ergodic f μ → μ ≪ (μH[(3 : ℝ)] : Measure M) →
            P.WindowConclusion Q μ f hL z) := by
  obtain ⟨hs',hc',hf'⟩ := model_lengths b A hA hu hs hc hf
  obtain ⟨η,hη,h⟩ := P.theoremD_window Q A (column b) hs' hc' hf' z hz
  obtain ⟨ε,hε,hl⟩ := Q.exists_split b A r hA hu hs hc hf hη
  refine ⟨min ε η,lt_min hε hη,?_⟩
  intro f hD
  obtain ⟨L,hL,hE,hw⟩ := hl f (fun x => (lt_min_iff.mp (hD x)).1)
  exact ⟨L,hL,fun μ _ => ⟨hw μ,h f hL (fun x => (lt_min_iff.mp (hD x)).2) hE μ⟩⟩

end ProjectiveModel
end
end LedrappierYoung.Vertical
