import TheoremBBridge.AmbientRelativeMass
import TheoremBBridge.AmbientRelativePatch

/-!
# A relative upper bound using the dimension of the vertical centre

Choose a base set of positive measure with Hausdorff dimension as close
as desired to the lower Hausdorff dimension of the base. Both projected
word tests can be imposed on its preimage.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

local notation "V(" m ")" => EuclideanSpace ℝ (Fin m)

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ Y} {T : X ≃ X} {π : Y → X} {C χ ψ d e a b u v : ℝ}
    {L J K : ℝ≥0} {S : Set Y} {E : Set X} {m : ℕ}
    {p q : Block X} {P Q : Block Y} {f : Y → V(m)}


open SmoothDynamics.GraphDimension

private theorem relative_set (H : RelativePatch π ν F m)
    (hp : MeasurePreserving π ν μ) (hl : LipschitzWith K π)
    (hs : Function.Semiconj π F T) (hs' : Function.Semiconj π F.symm T.symm)
    (hF : Ergodic F ν) (hI : Ergodic F.symm ν) (ht : Measurable T) (hi : Measurable T.symm)
    (hL : LipschitzWith L F) (hJ : LipschitzWith J F.symm)
    (hG : ∀ r > 0, WordGrowth ν F r) (hG' : ∀ r > 0, WordGrowth ν F.symm r)
    (hu : TerminalCost ν F a) (hv : TerminalCost ν F.symm b)
    (hbase : BaseSeen μ ht hi u v) (hE : MeasurableSet E) (he : 0 < μ E)
    (hd : dimH E < ENNReal.ofReal d) :
    measureDimH ν ≤ ENNReal.ofReal (d + (a-u) + (b-v) + m) := by
  obtain ⟨D,p,q,s,hD,hD',hd',hs₀,hb⟩ := hbase E hE he
  have hpos : 0 < ν (π ⁻¹' D) := by rwa [hp.measure_preimage hD'.nullMeasurableSet]
  obtain ⟨U,P,Q,f,χ,C,hU,hU',hu',hf,hf',hχ,hχ',hC,hT⟩ :=
    H.test hG hG' hL hJ (hp.measurable hD') hpos hs₀
  apply measureDimH_le_frequent hχ
  intro e hε
  have hg : (u+v) * -χ < d * -χ + (a * -χ + b * -χ + m * -χ) - e * -χ := by
    linarith only [mul_lt_mul_of_neg_right hε (neg_lt_zero.mpr hχ)]
  obtain ⟨g,hg,hg'⟩ := exists_between hg
  obtain ⟨A,hA,hA',ha,hbound⟩ :=
    uniform_seen hD' hp hu' hU (fun n => (scale_pos g n).le) (hb χ hχ hχ' g hg)
  apply spread_frequent hF hJ (hU'.inter (hp.measurable hA')) ha hC
  exact (hT.subset inter_subset_left).mass hp hl hs hs' (hU'.inter (hp.measurable hA'))
    (fun _ hx => hx.2) hf (fun _ hx => hf' _ hx.1) hF hI ht hi hχ hu hv hbound
    ((dimH_mono (hA.trans hD)).trans_lt hd) (by linarith only [hg'])

theorem relative_upper (H : RelativePatch π ν F m)
    (hp : MeasurePreserving π ν μ) (hl : LipschitzWith K π)
    (hs : Function.Semiconj π F T) (hs' : Function.Semiconj π F.symm T.symm)
    (hF : Ergodic F ν) (hI : Ergodic F.symm ν) (ht : Measurable T) (hi : Measurable T.symm)
    (hL : LipschitzWith L F) (hJ : LipschitzWith J F.symm)
    (hG : ∀ r > 0, WordGrowth ν F r) (hG' : ∀ r > 0, WordGrowth ν F.symm r)
    (hu : TerminalCost ν F a) (hv : TerminalCost ν F.symm b)
    (hbase : BaseSeen μ ht hi u v) (hfin : SmoothDynamics.GraphDimension.lowerHD μ ≠ ∞) :
    measureDimH ν ≤ ENNReal.ofReal ((SmoothDynamics.GraphDimension.lowerHD μ).toReal +
      (a-u) + (b-v) + m) := by
  have hc : Continuous (fun x => ENNReal.ofReal (x + (a-u) + (b-v) + (m:ℝ))) :=
    ENNReal.continuous_ofReal.comp
      (((continuous_id.add continuous_const).add continuous_const).add continuous_const)
  refine ge_of_tendsto ((hc.continuousWithinAt (x := (lowerHD μ).toReal)
    (s := Ioi (lowerHD μ).toReal)).tendsto) ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : (lowerHD μ).toReal < d)
  have he : lowerHD μ < ENNReal.ofReal d := by
    refine (ENNReal.ofReal_toReal hfin).symm.trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hd
  obtain ⟨E,hE,hpos,h⟩ : ∃ E : Set X, MeasurableSet E ∧ 0 < μ E ∧ dimH E < ENNReal.ofReal d := by
    by_contra! hw
    exact he.not_ge (le_iInf fun s => le_iInf₂ fun hs hp => hw s hs hp)
  exact relative_set H hp hl hs hs' hF hI ht hi hL hJ hG hG' hu hv hbase hE hpos h

end InvariantGraphs.TwoSided.Counting
