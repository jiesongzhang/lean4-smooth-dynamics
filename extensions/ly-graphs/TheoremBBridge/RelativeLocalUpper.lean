import TheoremBBridge.RelativeLocalInterpolate
import TheoremBBridge.AmbientRelativePatch

/-!
# The upper dimension estimate as a relative ball inequality

The pointwise inequality compares ordinary open balls for the two
measures. It requires no lower bound on the base ball mass and no
assumption on local dimension of either ambient measure.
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


theorem relative_mass_lower {M : ℝ≥0} (H : RelativePatch π ν F m)
    (hp : MeasurePreserving π ν μ) (hl : LipschitzWith K π)
    (hs : Function.Semiconj π F T) (hs' : Function.Semiconj π F.symm T.symm)
    (hF : Ergodic F ν) (hI : Ergodic F.symm ν) (ht : Measurable T) (hi : Measurable T.symm)
    (hL : LipschitzWith L F) (hJ : LipschitzWith J F.symm)
    (hG : ∀ r > 0, WordGrowth ν F r) (hG' : ∀ r > 0, WordGrowth ν F.symm r)
    (hu : TerminalCost ν F a) (hv : TerminalCost ν F.symm b)
    (hbase : BaseSeen μ ht hi u v) (hL' : LipschitzWith M T) :
    ∀ e > (a-u)+(b-v)+m, ∀ᵐ y ∂ν, ∃ K > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ.real (ball (π y) (K*r)) * r ^ e ≤ ν.real (ball y r) := by
  obtain ⟨D,p,q,s,hD,hD',hd',hs₀,hb⟩ := hbase univ MeasurableSet.univ (by simp)
  have hpos : 0 < ν (π ⁻¹' D) := by rwa [hp.measure_preimage hD'.nullMeasurableSet]
  obtain ⟨U,P,Q,f,χ,C,hU,hU',hu',hf,hf',hχ,hχ',hC,hT⟩ :=
    H.test hG hG' hL hJ (hp.measurable hD') hpos hs₀
  intro e he
  obtain ⟨d,hε,hde⟩ := exists_between he
  have hg : (u+v) * -χ < (a * -χ + b * -χ + m * -χ) - d * -χ := by
    linarith only [mul_lt_mul_of_neg_right hε (neg_lt_zero.mpr hχ)]
  obtain ⟨g,hg,hg'⟩ := exists_between hg
  obtain ⟨A,hA,hA',ha,hbound⟩ :=
    uniform_seen hD' hp hu' hU (fun n => (scale_pos g n).le) (hb χ hχ hχ' g hg)

  have ht' : MeasurePreserving T μ μ :=
    (hp.ergodic_of_ergodic_semiconj hF ht hs).toMeasurePreserving
  have hmass := (hT.subset inter_subset_left).mass_lower (e := d) hp hl hs hs'
    (hU'.inter (hp.measurable hA')) (fun _ hx => hx.2) hf (fun _ hx => hf' _ hx.1)
    hF hI ht hi hχ hu hv hbound (by linarith only [hg'])
  filter_upwards [spread_relative hF hJ ht' hL' hs (hU'.inter (hp.measurable hA')) ha hC hmass]
    with y hy
  obtain ⟨c,hc,t,ht,hm⟩ := hy
  exact relative_lower_radii hc ht hχ hde hm

end InvariantGraphs.TwoSided.Counting
