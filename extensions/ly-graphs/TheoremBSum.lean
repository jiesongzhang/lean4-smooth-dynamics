import TheoremBBridge.SumCases
import TheoremBBridge.AmbientGain

/-!
# Additive lower bound for both directions, including neutral factors

Theorem B in the manuscript uses the maximum of the forward and
backward gains. Here a common grid on the base allows both gains to
be retained, even when neither measure is hyperbolic.
-/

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

/-- For the same two flags the gains add in the lower bound, and
the hyperbolic case gives the exact identity. The theorem also
retains the equality criterion of Theorem B. -/
theorem theoremB_sum (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α) :
    ∃ (P : FactorFlag ν μ F.toEquiv T.toEquiv proj)
      (Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj),
      TangentComparison n d F T P ∧ TangentComparison n d F.symm T.symm Q ∧
      (∀ i, 1 ≤ i → i ≤ P.q → 0 ≤ P.defect i) ∧ P.defect P.q = 0 ∧
      (∀ i, 1 ≤ i → i ≤ Q.q → 0 ≤ Q.defect i) ∧ Q.defect Q.q = 0 ∧
      lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain ≤ lowerHD ν ∧
      (lowerHD ν = lowerHD μ →
        P.relative = 0 ∧ (∀ i, 1 ≤ i → i ≤ P.q → P.up.h i = P.base.h i) ∧
        (∀ i, 1 ≤ i → i ≤ Q.q → Q.up.h i = Q.base.h i)) ∧
      (NoZeroRate n ν F →
        InvariantGraphs.LedrappierYoung.Exact ν (P.up.δ P.q + Q.up.δ Q.q) ∧
        InvariantGraphs.LedrappierYoung.Exact μ (P.base.δ P.q + Q.base.δ Q.q) ∧
        measureDimH ν = measureDimH μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain) := by
  obtain ⟨P, Q, hP, hQ, ha, ha', hv, hv', _, heq, hex⟩ :=
    theoremB_general he hp hF hFi hf hfi hproj hfac hu hb
  refine ⟨P, Q, hP, hQ, ha, ha', hv, hv', ?_, heq, hex⟩
  rcases hP.sum_or_neutral hQ he hF hFi hf hfi hproj hu hb with h | ⟨hn, hq, hr⟩
  · exact h
  · exact hP.lower_both hQ he hF hFi hf hfi hu hb hn hq hr

end LedrappierYoung
