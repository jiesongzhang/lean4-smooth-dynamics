import TheoremBBridge.FactorBall

/-!
# Pointwise bounds from the same two tangent flags

If the extension is hyperbolic, both pointwise dimensions exist.
Otherwise the two estimates use different tests. The comparison of
dilated balls makes the two radii identical.
-/

open Metric
open ErgodicTheory
open InvariantGraphs.SpectralOrder InvariantGraphs.LedrappierYoung
open ErgodicTheory.Multifractal InvariantGraphs.TwoSided.Counting
open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped Topology ENNReal NNReal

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

theorem TangentComparison.relative_pointwise (hP : TangentComparison n d F T P)
    (hQ : TangentComparison n d F.symm T.symm Q)
    (he : Ergodic F ν)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hproj : IsSubmersion I(n) I(d) 1 proj)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α)
    {m k : ℕ} (hm : CenterRank n ν F m) (hk : CenterRank d μ T k) :
    RelativePointwise ν μ proj (P.gain + Q.gain) (P.gain + Q.gain + ↑(m-k)) := by
  have ht : Ergodic T μ :=
    P.factor.ergodic_of_ergodic_semiconj he T.measurable P.intertwines
  by_cases hn : NoZeroRate n ν F
  · have hbase := hn.factor (F := F) he P.factor hF hFi hf hfi hproj P.intertwines
    obtain ⟨hν,hμ⟩ := hP.exact_measures hQ he ht hF hFi hf hfi hu hb hn hbase
    refine RelativePointwise.of_limit ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    filter_upwards [hν.1, P.factor.quasiMeasurePreserving.ae hμ.1] with y hy hx
    rw [← P.dimension_identity, ← Q.dimension_identity, show
        P.up.δ P.q - P.base.δ P.q + (Q.up.δ Q.q - Q.base.δ Q.q) =
        P.up.δ P.q + Q.up.δ Q.q - (P.base.δ P.q + Q.base.δ Q.q) by ring]
    exact hy.2.sub hx.2
  obtain ⟨_,_,_,patches⟩ := choose_metric_patches (d:=d) (X:=X)
  obtain ⟨_,_,_,_,_,_,P₀,_,hu₀,hball⟩ := Atlas.manifold_atlas patches hfi (hb.inverse hf hfi)
  obtain ⟨_,_,_,_,hl,j⟩ := P₀.embedding hu₀ hball
  refine RelativePointwise.of_scaled P.factor hl j
    (hP.upper_ball hQ he hF hFi hf hfi hu hb hn) ?_
  have h := relative_patch hF hFi hproj.contMDiff
    (excess_bound he P.factor hF hFi hf hfi hproj P.intertwines hm hk)
  have he' := Ergodic.symm (e := F) he
  have hn' : ¬ NoZeroRate n ν F.symm := fun h => hn (h.symm he' hFi hF)
  have hu' := hu.inverse hF hFi
  have hQ' := (center_geometry he hF hFi hu hn).2
  have hP' := (center_geometry he' hFi hF hu' hn').2
  obtain ⟨_, hL⟩ := smooth_lipschitz hF
  obtain ⟨_, hJ⟩ := smooth_lipschitz hFi
  obtain ⟨_, hT⟩ := smooth_lipschitz hf
  rw [← P.dimension_identity, ← Q.dimension_identity]
  exact relative_mass_lower h P.factor P.lip P.intertwines Q.intertwines he he'
    T.measurable T.symm.measurable hL hJ hP' hQ' (hP.up_cost he hF hFi hu hn)
    (hQ.up_cost he' hFi hF hu' hn') (hP.base_seen hQ ht hf hfi hb) hT

end LedrappierYoung
