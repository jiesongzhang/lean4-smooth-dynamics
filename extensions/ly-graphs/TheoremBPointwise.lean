import TheoremBBridge.VerticalZero
import TheoremBBridge.RelativeTransfer

/-!
# Relative pointwise dimension for a smooth factor

For almost every center, compare logarithmic masses of the two
open balls at the same radius. If the vertical Lyapunov spectrum
omits zero, their difference converges even without assuming the
existence of a local dimension on the base.
-/

open scoped Topology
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

/-- Both pointwise inequalities, the vertical zero test, and transfer
of exact dimensionality in both directions. -/
theorem theoremB_pointwise (he : Ergodic F ν) (hp : MeasurePreserving proj ν μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj) (hfac : Function.Semiconj proj F T)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α) :
    ∃ (P : FactorFlag ν μ F.toEquiv T.toEquiv proj)
      (Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj),
      TangentComparison n d F T P ∧ TangentComparison n d F.symm T.symm Q ∧
      ∃ m k : ℕ, CenterRank n ν F m ∧ CenterRank d μ T k ∧ k ≤ m ∧
        (∀ᵐ y ∂ν, 0 ∈ verticalRates n d F.toEquiv proj y ↔ k < m) ∧
        RelativePointwise ν μ proj (P.gain + Q.gain) (P.gain + Q.gain + ↑(m-k)) ∧
        lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain ≤ lowerHD ν ∧
        measureDimH ν ≤ lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain + ↑(m-k) ∧
        ((∀ᵐ y ∂ν, 0 ∉ verticalRates n d F.toEquiv proj y) →
          measureDimH ν = measureDimH μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain ∧
          (∀ᵐ y ∂ν, Tendsto (relativeSlope ν μ proj y) (𝓝[>] 0) (𝓝 (P.gain + Q.gain))) ∧
          (∀ᵐ y ∂ν, ∀ s : ℝ, HasLocalDimension ν y (s + (P.gain + Q.gain)) ↔
            HasLocalDimension μ (proj y) s) ∧
          ∀ s : ℝ, InvariantGraphs.LedrappierYoung.Exact ν (s + (P.gain + Q.gain)) ↔
            InvariantGraphs.LedrappierYoung.Exact μ s) := by
  obtain ⟨P,Q,hP,hQ,_,_,_,_,hlo,_,_,⟨m,k,hm,hk,hle,hhi,heq⟩,_⟩ :=
    theoremB_relative he hp hF hFi hf hfi hproj hfac hu hb
  have htest := CenterRank.vertical_zero_iff he hp hF hFi hf hfi hproj hfac hm hk
  have h := hP.relative_pointwise hQ he hF hFi hf hfi hproj hu hb hm hk
  refine ⟨P,Q,hP,hQ,m,k,hm,hk,hle,htest,h,hlo,hhi,?_⟩
  intro hz
  obtain ⟨_, hy, hy'⟩ := (htest.and hz).exists
  have hrank : m = k := le_antisymm (le_of_not_gt fun hlt => hy' (hy.mpr hlt)) hle
  rw [hrank, Nat.sub_self, Nat.cast_zero, add_zero] at h
  exact ⟨heq hrank, h.limit, h.local_iff hp, h.exact_iff hp⟩

end LedrappierYoung
