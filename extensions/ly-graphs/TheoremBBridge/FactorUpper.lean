import TheoremBBridge.FactorSeen
import TheoremBBridge.AmbientRelativeUpper
import TheoremBBridge.ErgodicDimension
import TheoremBSum

/-!
# Relative upper bound from local center charts

All one-sided costs and both small-scale tests on the base come from
the same aligned flags as in the additive lower bound.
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

theorem TangentComparison.upper_patch (hP : TangentComparison n d F T P)
    (hQ : TangentComparison n d F.symm T.symm Q)
    (he : Ergodic F ν)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α)
    (hn : ¬ NoZeroRate n ν F) {m : ℕ} (h : RelativePatch proj ν F.toEquiv m) :
    measureDimH ν ≤ lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain + m := by
  have ht : Ergodic T μ :=
    P.factor.ergodic_of_ergodic_semiconj he T.measurable P.intertwines
  have he' := Ergodic.symm (e := F) he
  have hn' : ¬ NoZeroRate n ν F.symm := fun h => hn (h.symm he' hFi hF)
  have hu' := hu.inverse hF hFi
  have hQ' := (center_geometry he hF hFi hu hn).2
  have hP' := (center_geometry he' hFi hF hu' hn').2
  obtain ⟨_, hL⟩ := smooth_lipschitz hF
  obtain ⟨_, hJ⟩ := smooth_lipschitz hFi
  have hfin : lowerHD μ ≠ ∞ := riemannian_lowerHD_ne_top d μ
  have hrel := relative_upper h P.factor P.lip P.intertwines Q.intertwines he he'
    T.measurable T.symm.measurable hL hJ hP' hQ' (hP.up_cost he hF hFi hu hn)
    (hQ.up_cost he' hFi hF hu' hn') (hP.base_seen hQ ht hf hfi hb) hfin
  rw [P.dimension_identity, Q.dimension_identity, ENNReal.ofReal_add
    (add_nonneg (add_nonneg ENNReal.toReal_nonneg P.gain_nonneg) Q.gain_nonneg)
      (Nat.cast_nonneg m),
    ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg P.gain_nonneg) Q.gain_nonneg,
    ENNReal.ofReal_add ENNReal.toReal_nonneg P.gain_nonneg,
    ENNReal.ofReal_toReal hfin, ENNReal.ofReal_natCast] at hrel
  exact hrel

end LedrappierYoung
