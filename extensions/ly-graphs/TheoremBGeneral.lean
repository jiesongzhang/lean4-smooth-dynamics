import TheoremBExact
import TheoremBBridge.NeutralFlag
import TheoremBBridge.AmbientBound

/-!
# Comparison under projection, including zero exponents

The two entropy and dimension formulas concern conditional measures.
They yield the lower bound without an ambient product theorem. On
the very same flags a hyperbolic extension also gives the exact
ambient comparison.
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

/-- The flags used in the comparison have all their labels and
increments realized by the two derivative spectra. -/
theorem tangent_factors_general (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α) :
    ∃ (P : FactorFlag ν μ F.toEquiv T.toEquiv proj)
      (Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj),
      TangentComparison n d F T P ∧ TangentComparison n d F.symm T.symm Q := by
  have ht := hp.ergodic_of_ergodic_semiconj he T.measurable hfac
  obtain ⟨R, R', _⟩ := ledrappier_young_two_sided_general he hF hFi hu
  obtain ⟨B, B', _⟩ := ledrappier_young_two_sided_general ht hf hfi hb
  obtain ⟨P, hP⟩ := tangent_factor_of_formula he hp hF hFi hf hfi hproj hfac hb R B
  have hrev : Function.Semiconj proj F.symm T.symm := by
    intro z
    apply T.injective
    rw [T.apply_symm_apply, ← hfac, F.apply_symm_apply]
  obtain ⟨Q, hQ⟩ := tangent_factor_of_formula (F := F.symm) (T := T.symm) (Ergodic.symm (e := F) he)
    hp hFi hF hfi hf hproj hrev (hb.inverse hf hfi) R' B'
  exact ⟨P, Q, hP, hQ⟩

/-- Theorem B. Covers neutral exponents in arbitrary dimension. The
final implication recovers equality for hyperbolic measures. -/
theorem theoremB_general (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α) :
    ∃ (P : FactorFlag ν μ F.toEquiv T.toEquiv proj)
      (Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj),
      TangentComparison n d F T P ∧ TangentComparison n d F.symm T.symm Q ∧
      (∀ i, 1 ≤ i → i ≤ P.q → 0 ≤ P.defect i) ∧ P.defect P.q = 0 ∧
      (∀ i, 1 ≤ i → i ≤ Q.q → 0 ≤ Q.defect i) ∧ Q.defect Q.q = 0 ∧
      lowerHD μ + ENNReal.ofReal (max P.gain Q.gain) ≤ lowerHD ν ∧
      (lowerHD ν = lowerHD μ →
        P.relative = 0 ∧ (∀ i, 1 ≤ i → i ≤ P.q → P.up.h i = P.base.h i) ∧
        (∀ i, 1 ≤ i → i ≤ Q.q → Q.up.h i = Q.base.h i)) ∧
      (NoZeroRate n ν F →
        InvariantGraphs.LedrappierYoung.Exact ν (P.up.δ P.q + Q.up.δ Q.q) ∧
        InvariantGraphs.LedrappierYoung.Exact μ (P.base.δ P.q + Q.base.δ Q.q) ∧
        measureDimH ν = measureDimH μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain) := by
  obtain ⟨P, Q, hP, hQ⟩ := tangent_factors_general he hp hF hFi hf hfi hproj hfac hu hb
  obtain ⟨ha, ha', hv, hv', hdim⟩ := InvariantGraphs.theoremB P Q
  refine ⟨P, Q, hP, hQ, ha, ha', hv, hv', hdim, fun heq => ?_, fun hn => ?_⟩
  · have hfin := riemannian_lowerHD_ne_top d μ
    obtain ⟨hr, hs⟩ := P.entropy_eq_of_equal_lowerHD hfin heq
    exact ⟨hr, hs, (Q.entropy_eq_of_equal_lowerHD hfin heq).2⟩
  · have ht := hp.ergodic_of_ergodic_semiconj he T.measurable hfac
    have hz := hn.factor (F := F) he hp hF hFi hf hfi hproj hfac
    obtain ⟨hν, hμ⟩ := hP.exact_measures hQ he ht hF hFi hf hfi hu hb hn hz
    exact ⟨hν, hμ, (theoremB_exact P Q hν.1 hμ.1).1⟩

end LedrappierYoung
