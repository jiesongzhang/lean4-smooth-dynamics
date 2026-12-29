import TheoremBNeutral

/-!
# Degenerate and hyperbolic cases of the two-sided sum

If one list of positive exponents is empty, the corresponding
gain vanishes. In the hyperbolic case local addition already gives
equality. Thus only the case of two nonempty lists with a neutral
direction upstairs needs an additional comparison argument.
-/

open ErgodicTheory.Multifractal InvariantGraphs.TwoSided.Counting
open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped ENNReal NNReal

namespace LedrappierYoung

theorem empty_gain {Y X : Type} [MetricSpace Y] [MetricSpace X]
    [MeasurableSpace Y] [MeasurableSpace X] [StandardBorelSpace Y] [StandardBorelSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ Y} {T : X ≃ X} {proj : Y → X}
    (P : FactorFlag ν μ F T proj) (h : P.q = 0) : P.gain = 0 := by
  have hu := (congrArg P.up.δ h).trans P.up.δ_zero
  have hb := (congrArg P.base.δ h).trans P.base.δ_zero
  rw [← P.dimension_identity, hu, hb, sub_zero]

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

/-- The preexisting comparison and the exact dimension branch settle all
cases with an empty flag or a hyperbolic extension. -/
theorem TangentComparison.sum_or_neutral
    (hP : TangentComparison n d F T P) (hQ : TangentComparison n d F.symm T.symm Q)
    (he : Ergodic F ν)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α) :
    (lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain ≤ lowerHD ν) ∨
      (¬ NoZeroRate n ν F) ∧ P.q ≠ 0 ∧ Q.q ≠ 0 := by
  by_cases hn : NoZeroRate n ν F
  · left
    have ht : Ergodic T μ :=
      P.factor.ergodic_of_ergodic_semiconj he T.measurable P.intertwines
    have hz := hn.factor (F := F) he P.factor hF hFi hf hfi hproj P.intertwines
    obtain ⟨hν, hμ⟩ := hP.exact_measures hQ he ht hF hFi hf hfi hu hb hn hz
    have h := (theoremB_exact P Q hν.1 hμ.1).1
    rw [lowerHD_eq_measureLowerDimH (ν := μ), lowerHD_eq_measureLowerDimH (ν := ν),
      hμ.2.2, hν.2.2, ← hμ.2.1, ← hν.2.1, h]
    exact le_rfl
  obtain ⟨_, _, _, _, hdim⟩ := InvariantGraphs.theoremB P Q
  change lowerHD μ + ENNReal.ofReal (max P.gain Q.gain) ≤ lowerHD ν at hdim
  by_cases hq : P.q = 0
  · left
    rw [empty_gain P hq] at hdim ⊢
    simpa only [ENNReal.ofReal_zero, add_zero, max_eq_right Q.gain_nonneg] using hdim
  by_cases hr : Q.q = 0
  · left
    rw [empty_gain Q hr] at hdim ⊢
    simpa only [ENNReal.ofReal_zero, add_zero, max_eq_left P.gain_nonneg] using hdim
  exact .inr ⟨hn, hq, hr⟩

end LedrappierYoung
