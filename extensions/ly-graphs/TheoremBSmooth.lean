import TheoremBBridge.SpectralFactor
import TheoremBBridge.Spectrum
import LedrappierYoung.NeutralFormula

/-!
# Theorem B for smooth factors of hyperbolic measures

Both comparisons are constructed from the derivative. The only
spectral condition at the entry point is the absence of zero rates
upstairs. In particular, the dimension inequality has no partition,
local product, or projection-of-atoms hypothesis. The ambient equality
can be deduced separately from local product estimates.
-/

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

/-- Assemble one direction. The two flags may use different frames,
observations, cutoffs, and numbers of positive rates. -/
theorem tangent_factor_of_formula (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hh : ChartHolder d T α) (R : EntropyDimensionFormula n ν F)
    (B : EntropyDimensionFormula d μ T) :
    ∃ P : FactorFlag ν μ F.toEquiv T.toEquiv proj, TangentComparison n d F T P := by
  obtain ⟨_, _, _, _, _, _, _, S, G⟩ := R
  obtain ⟨_, _, _, _, _, _, _, D, H⟩ := B
  have ht := hp.ergodic_of_ergodic_semiconj he T.measurable hfac
  have hi := S.factor_inclusion D he hp hF hFi hf hfi hproj hfac
  have A := G.alignment H S.decreasing D.decreasing hi
  have E := D.leafSpectrum ht hf hfi hh
  obtain ⟨_, hl⟩ := smooth_lipschitz hproj.contMDiff
  exact ⟨_, UnstableFlag.factor_realized S D G H he.toMeasurePreserving ht.toMeasurePreserving
    hp hfac hl hfi.continuous E A⟩

/-- Specialization to hyperbolic flag inputs. -/
theorem tangent_factor (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hh : ChartHolder d T α) (R : RiemannianFormula n ν F)
    (B : RiemannianFormula d μ T) :
    ∃ P : FactorFlag ν μ F.toEquiv T.toEquiv proj, TangentComparison n d F T P := by
  exact tangent_factor_of_formula he hp hF hFi hf hfi hproj hfac hh
    R.toEntropyDimensionFormula B.toEntropyDimensionFormula

/-- Hyperbolicity on the base follows by surjectivity of the derivative.
The backward direction uses the same factor and transported measure. -/
theorem tangent_factors (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α) (hn : NoZeroRate n ν F) :
    ∃ (P : FactorFlag ν μ F.toEquiv T.toEquiv proj)
      (Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj),
      TangentComparison n d F T P ∧ TangentComparison n d F.symm T.symm Q := by
  have ht := hp.ergodic_of_ergodic_semiconj he T.measurable hfac
  have hz := hn.factor (F := F) he hp hF hFi hf hfi hproj hfac
  obtain ⟨R, R', _⟩ := ledrappier_young_both he hF hFi hu hn
  obtain ⟨B, B', _⟩ := ledrappier_young_both ht hf hfi hb hz
  obtain ⟨P, hP⟩ := tangent_factor he hp hF hFi hf hfi hproj hfac hb R B
  have hrev : Function.Semiconj proj F.symm T.symm := by
    intro z
    apply T.injective
    rw [T.apply_symm_apply, ← hfac, F.apply_symm_apply]
  obtain ⟨Q, hQ⟩ := tangent_factor (F := F.symm) (T := T.symm) (Ergodic.symm (e := F) he)
    hp hFi hF hfi hf hproj hrev (hb.inverse hf hfi) R' B'
  exact ⟨P, Q, hP, hQ⟩

/-- Nonnegativity, endpoint identities and the two-sided lower bound
for C¹ diffeomorphisms with locally Hölder derivative. Equality of finite
lower dimensions forces equality of all the partial entropies. -/
theorem theoremB_smooth (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α) (hn : NoZeroRate n ν F) :
    ∃ (P : FactorFlag ν μ F.toEquiv T.toEquiv proj)
      (Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj),
      TangentComparison n d F T P ∧ TangentComparison n d F.symm T.symm Q ∧
      (∀ i, 1 ≤ i → i ≤ P.q → 0 ≤ P.defect i) ∧ P.defect P.q = 0 ∧
      (∀ i, 1 ≤ i → i ≤ Q.q → 0 ≤ Q.defect i) ∧ Q.defect Q.q = 0 ∧
      lowerHD μ + ENNReal.ofReal (max P.gain Q.gain) ≤ lowerHD ν ∧
      (lowerHD μ ≠ ∞ → lowerHD ν = lowerHD μ →
        P.relative = 0 ∧ (∀ i, 1 ≤ i → i ≤ P.q → P.up.h i = P.base.h i) ∧
        (∀ i, 1 ≤ i → i ≤ Q.q → Q.up.h i = Q.base.h i)) := by
  obtain ⟨P, Q, hP, hQ⟩ := tangent_factors he hp hF hFi hf hfi hproj hfac hu hb hn
  obtain ⟨ha, hab, hb', hbb, hdim⟩ := theoremB P Q
  refine ⟨P, Q, hP, hQ, ha, hab, hb', hbb, hdim, fun hfin heq => ?_⟩
  obtain ⟨hr, hs⟩ := P.entropy_eq_of_equal_lowerHD hfin heq
  exact ⟨hr, hs, (Q.entropy_eq_of_equal_lowerHD hfin heq).2⟩

end LedrappierYoung
