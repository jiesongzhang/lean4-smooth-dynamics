import TheoremBBridge.FactorUpper
import TheoremBBridge.SpectrumExcess
import TheoremBBridge.AmbientRelativeGeometry

/-!
# Two-sided relative bounds with vertical neutral multiplicity

Let m and k be the ranks of the zero exponent upstairs and downstairs.
Only m - k, the dimension of the vertical part of the neutral space,
is needed for the error in the upper bound. Both measures may have
neutral directions. The two gains add in the lower bound.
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

theorem TangentComparison.upper_relative (hP : TangentComparison n d F T P)
    (hQ : TangentComparison n d F.symm T.symm Q)
    (he : Ergodic F ν)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α)
    {m k : ℕ} (hm : CenterRank n ν F m) (hk : CenterRank d μ T k) :
    measureDimH ν ≤ lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain + ↑(m-k) := by
  by_cases hn : NoZeroRate n ν F
  · have ht : Ergodic T μ :=
      P.factor.ergodic_of_ergodic_semiconj he T.measurable P.intertwines
    obtain ⟨_, l, _, hl, _, h⟩ := hP.neutral_bounds hQ he ht hF hFi hf hfi hu hb
    have hm' := hm.unique hn.centerRank
    rw [hl.unique hm] at h
    simpa only [hm', Nat.zero_sub] using h
  exact hP.upper_patch hQ he hF hFi hf hfi hu hb hn
    (relative_patch hF hFi hproj.contMDiff
      (excess_bound he P.factor hF hFi hf hfi hproj P.intertwines hm hk))

/-- Bounds with an error exactly equal to the vertical neutral rank.
The equality when both ambient neutral ranks agree is a statement about
Hausdorff dimensions. It does not assume exact dimensionality. -/
theorem theoremB_relative (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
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
      measureDimH μ = lowerHD μ ∧ measureDimH ν = lowerHD ν ∧
      (∃ m k : ℕ, CenterRank n ν F m ∧ CenterRank d μ T k ∧ k ≤ m ∧
        measureDimH ν ≤ lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain + ↑(m-k) ∧
        (m = k → measureDimH ν = measureDimH μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain)) ∧
      (lowerHD ν = lowerHD μ →
        P.relative = 0 ∧ (∀ i, 1 ≤ i → i ≤ P.q → P.up.h i = P.base.h i) ∧
        (∀ i, 1 ≤ i → i ≤ Q.q → Q.up.h i = Q.base.h i)) ∧
      (NoZeroRate n ν F →
        InvariantGraphs.LedrappierYoung.Exact ν (P.up.δ P.q + Q.up.δ Q.q) ∧
        InvariantGraphs.LedrappierYoung.Exact μ (P.base.δ P.q + Q.base.δ Q.q) ∧
        measureDimH ν = measureDimH μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain) := by
  obtain ⟨P, Q, hP, hQ, ha, ha', hv, hv', hlow, heq, hex⟩ :=
    theoremB_sum he hp hF hFi hf hfi hproj hfac hu hb
  have ht := hp.ergodic_of_ergodic_semiconj he T.measurable hfac
  obtain ⟨_, hL⟩ := smooth_lipschitz hfi
  obtain ⟨_, hJ⟩ := smooth_lipschitz hFi
  have hb' := ergodic_dimension (T := T.toEquiv) ht hL
  have hu' := ergodic_dimension (T := F.toEquiv) he hJ
  obtain ⟨k, m, hk, hm, _⟩ := hP.neutral_bounds hQ he ht hF hFi hf hfi hu hb
  have hle := CenterRank.factor_le he hp hF hFi hf hfi hproj hfac hm hk
  have hhi := hP.upper_relative hQ he hF hFi hf hfi hproj hu hb hm hk
  refine ⟨P, Q, hP, hQ, ha, ha', hv, hv', hlow, hb', hu', ⟨m, k, hm, hk, hle, hhi, ?_⟩,
    heq, hex⟩
  rintro rfl
  rw [hb']
  exact le_antisymm (by simpa using hhi) (hlow.trans_eq hu'.symm)

end LedrappierYoung
