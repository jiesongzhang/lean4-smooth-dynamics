import TheoremBBridge.AmbientRelative
import TheoremBBridge.AmbientCombine

/-!
# Two-directional lower bound on all positive sets

Each expansion argument can start from an arbitrary positive Borel set.
One iteration in each direction produces common centres and common
radii, leaving room to use the two projected tests simultaneously.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ Y} {π : Y → X} {K χ d e : ℝ} {L : ℝ≥0} {S : Set Y}
    {D E : Label X} {p q : Block Y} {P Q C : ℕ → Block Y}

open SmoothDynamics.GraphDimension


variable {A B : Label Y} {a b u v : ℝ} {J R : ℝ≥0}

theorem PlaqueExpansion.lower_both {a' b' a₀ b₀ : ℝ}
    (H : PlaqueExpansion ν F A a₀) (H' : PlaqueExpansion ν F.symm B b₀)
    (G : WordGrowth ν F a') (G' : WordGrowth ν F.symm b')
    (hab : a' < a₀) (hab' : b' < b₀) (ht : Ergodic F ν) (hi : Ergodic F.symm ν)
    (hl : LipschitzWith L F) (hj : LipschitzWith J F.symm)
    (hp : MeasurePreserving π ν μ) (hr : LipschitzWith R π)
    (hD : ProjectedCost ν F (D.pull π hp.measurable))
    (hE : ProjectedCost ν F.symm (E.pull π hp.measurable))
    (hm : HasMesh X)
    (ha : ∀ᵐ x ∂ν, HasLocalDimension (A.law ν x) x a)
    (hb : ∀ᵐ x ∂ν, HasLocalDimension (B.law ν x) x b)
    (hu : ∀ᵐ x ∂μ, HasLocalDimension (D.law μ x) x u)
    (hv : ∀ᵐ x ∂μ, HasLocalDimension (E.law μ x) x v)
    (hd : ENNReal.ofReal d ≤ lowerHD μ) :
    ENNReal.ofReal (d + (a-u) + (b-v)) ≤ lowerHD ν := by
  refine le_iInf fun S => le_iInf₂ fun hS hμ => ?_
  obtain ⟨p,U,s,hU,hu₀,hu',hs,h₁⟩ := H.overlap G hab ht hl hS hμ
  obtain ⟨q,V,t,hV,hv₀,hv',htv,h₂⟩ := H'.overlap G' hab' hi hj hu₀ hu'
  obtain ⟨_,h₃,h₄⟩ := h₁ V hV (min s t) (min_le_left _ _)
  obtain ⟨_,h₅,h₆⟩ := h₂ V (Subset.refl V) (min s t) (min_le_right _ _)
  have hc : Continuous (fun e => ENNReal.ofReal (e+(a-u)+(b-v))) := by
    exact ENNReal.continuous_ofReal.comp ((continuous_id.add continuous_const).add continuous_const)
  refine le_of_tendsto ((hc.continuousWithinAt (x:=d) (s:=Iio d)).tendsto) ?_
  filter_upwards [self_mem_nhdsWithin] with e (he : e<d)
  exact (le_dimH_relative hp hr hD hE ht hi hv₀ hv' hm p q (lt_min hs htv)
    h₃ h₅ h₄ h₆ ha hb hu hv hd he).trans (dimH_mono (hV.trans hU))

end InvariantGraphs.TwoSided.Counting
