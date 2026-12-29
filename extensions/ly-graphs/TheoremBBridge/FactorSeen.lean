import TheoremBBridge.BaseSeen
import TheoremBBridge.AmbientCost
import TheoremBBridge.SpectralFactor

/-!
# Upper estimates for the two flags in a tangent comparison

The alignment with a possibly finer list upstairs preserves the last
dimension on the base, including the empty-list case.
-/

open ErgodicTheory
open InvariantGraphs.SpectralOrder InvariantGraphs.LedrappierYoung
open ErgodicTheory.Multifractal InvariantGraphs.TwoSided.Counting
open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped ENNReal NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {n d : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)]
    [IsContinuousRiemannianBundle V(n) TX(n,Y)] [IsRiemannianManifold I(n) Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ᵐ Y} {T : X ≃ᵐ X} {proj : Y → X} {α β : ℝ}

variable {P : FactorFlag ν μ F.toEquiv T.toEquiv proj}
    {Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj}

omit [IsContinuousRiemannianBundle V(n) TX(n,Y)] [IsRiemannianManifold I(n) Y] in
theorem TangentComparison.base_seen (hP : TangentComparison n d F T P)
    (hQ : TangentComparison n d F.symm T.symm Q) (ht : Ergodic T μ)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hb : ChartHolder d T α) :
    BaseSeen μ (T := T.toEquiv) ht.measurable T.symm.measurable (P.base.δ P.q) (Q.base.δ Q.q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, S, _, G, J, _, _, _, _, _, _, hδ⟩ := hP
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, R, _, H, J', _, _, _, _, _, _, hε⟩ := hQ
  simp only [hδ, hε, J.last, J'.last]
  exact G.seen H S R ht hf hfi hb

omit [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X] in
theorem TangentComparison.up_cost (hP : TangentComparison n d F T P) (he : Ergodic F ν)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hu : ChartHolder n F β) (hn : ¬ NoZeroRate n ν F) :
    TerminalCost ν F.toEquiv (P.up.δ P.q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, S, _, G, _, _, _, _, _, hδ, _⟩ := hP
  rw [hδ]
  exact G.terminal_cost S he hF hFi hu hn

end LedrappierYoung
