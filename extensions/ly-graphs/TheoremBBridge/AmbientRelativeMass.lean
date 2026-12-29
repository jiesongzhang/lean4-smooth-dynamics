import TheoremBBridge.AmbientRelativeVolume
import TheoremBBridge.AmbientRelativeFrequent

/-!
# A lower mass bound with the dimension of the base subtracted

The balls used to read a name upstairs may shrink very slightly faster
than the balls tested downstairs. The extra margin in the word bound
absorbs this discrepancy in the radii.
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

private theorem radius_power (χ : ℝ) (m : ℕ) :
    HasRate (fun n => scale (-χ) n ^ m) (m * -χ) := by
  refine (show (fun n => scale (-χ) n ^ m) = scale (m * -χ) from ?_) ▸ scale_rate _
  funext n
  rw [scale, scale, ← Real.exp_nat_mul]
  congr 1
  ring


theorem RelativeTest.mass (H : RelativeTest π F S P Q f χ C) {g : ℝ}
    (hp : MeasurePreserving π ν μ) (hl : LipschitzWith K π)
    (hs : Function.Semiconj π F T) (hs' : Function.Semiconj π F.symm T.symm)
    (hS : MeasurableSet S) (hE : MapsTo π S E)
    (hf : Measurable f) (hb : ∀ y ∈ S, ‖f y‖ ≤ 4)
    (hF : Ergodic F ν) (hI : Ergodic F.symm ν) (ht : Measurable T) (hi : Measurable T.symm)
    (hχ : 0 < χ) (hu : TerminalCost ν F a) (hv : TerminalCost ν F.symm b)
    (hbase : ∀ᶠ n in atTop, ∀ x,
      μ.real (seen E (centeredWord ht p.meas n) (scale (-χ) n/2) x) *
      μ.real (seen E (centeredWord hi q.meas n) (scale (-χ) n/2) x) ≤ scale g n)
    (hd : dimH E < ENNReal.ofReal d)
    (he : e * -χ < d * -χ + (a * -χ + b * -χ + m * -χ) - g) :
    ∀ᵐ y ∂ν, y ∈ S → ∃ᶠ n in atTop,
      scale (e * -χ) n ≤ ν.real (ball y (C * scale (-χ) n)) := by
  let ε := (d * -χ + (a * -χ + b * -χ + m * -χ) - g - e * -χ)/3
  have hε : 0 < ε := div_pos (sub_pos.mpr he) (by norm_num)
  let u := a * -χ - ε
  let v := b * -χ - ε
  have hc (k : ℝ) : Tendsto (fun x : ℝ => k * -x) (𝓝[>] χ) (𝓝 (k * -χ)) :=
    (continuous_const.mul continuous_id.neg).continuousWithinAt
  obtain ⟨ψ,hψ,hu',hv'⟩ := ((show ∀ᶠ x in 𝓝[>] χ, χ < x from self_mem_nhdsWithin).and
    (((hc a).eventually_const_lt (show u < a * -χ from sub_lt_self _ hε)).and
      ((hc b).eventually_const_lt (show v < b * -χ from sub_lt_self _ hε)))).exists
  obtain ⟨c,hc',hvol⟩ := H.volume hp hl hs hs' hS hE hf hb hF.measurable hI.measurable
    ht hi hχ hψ hbase
  have h₁ := hu.seen hF hI.measurable (extended hp.measurable P p) hS (hχ.trans hψ) hu'
  have h₂ := hv.seen hI hF.measurable (extended hp.measurable Q q) hS (hχ.trans hψ) hv'
  have hr := ((scale_rate (d * -χ)).mul (((scale_rate u).mul (scale_rate v)).mul
    ((hasRate_const hc').mul (radius_power χ m)))).div (loss_rate.mul (scale_rate g))
  have he' : e * -χ < d * -χ + (u + v + (0 + m * -χ)) - (0 + g) := by
    unfold u v ε
    linarith only [he]
  filter_upwards [hvol,h₁,h₂,hp.quasiMeasurePreserving.ae (frequent_base hχ hd)]
    with y hy h₁y h₂y hdy hys
  refine ((hdy (hE hys)).and_eventually ((hy hys).and ((h₁y hys).and
    ((h₂y hys).and (scale_le_of_rate hr he'))))).mono ?_
  rintro n ⟨hdn,hn,h₁n,h₂n,h₃n⟩
  have hpos := scale_pos (-χ) n
  apply h₃n.trans
  refine (div_le_iff₀' (mul_pos (loss_pos n) (scale_pos _ _))).mpr ?_
  rw [mul_assoc (loss n), mul_comm (scale g n), ← mul_assoc (loss n)]
  exact le_trans (mul_le_mul hdn (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁n h₂n (scale_pos _ _).le measureReal_nonneg) (by positivity))
    (by have := scale_pos u n; have := scale_pos v n; positivity) measureReal_nonneg) hn

end InvariantGraphs.TwoSided.Counting
