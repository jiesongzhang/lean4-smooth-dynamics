import TheoremBBridge.RelativeLocalMass

/-!
# Transferring a relative ball bound along the orbit

For a fixed visit time, the Lipschitz estimate on the base is used
forward and the one on the extension backward.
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


open SmoothDynamics.PesinBlocks

omit [CompactSpace X] [CompactSpace Y] in
theorem spread_relative (hF : Ergodic F ν) (hJ : LipschitzWith J F.symm)
    (hT : MeasurePreserving T μ μ) (hL : LipschitzWith L T)
    (hs : Function.Semiconj π F T) (hS : MeasurableSet S) (hpos : 0 < ν S) (hC : 0 < C)
    (h : ∀ᵐ y ∂ν, y ∈ S → ∀ᶠ n in atTop,
      μ.real (ball (π y) (scale (-χ) n / 4)) * scale (d * -χ) n ≤
        ν.real (ball y (C * scale (-χ) n))) :
    ∀ᵐ y ∂ν, ∃ c > 0, ∃ s > 0, ∀ᶠ n in atTop,
      μ.real (ball (π y) (s * scale (-χ) n)) * scale (d * -χ) n ≤
        ν.real (ball y (c * scale (-χ) n)) := by
  have hall := ae_all_iff.mpr fun m : ℕ =>
    (hF.toMeasurePreserving.iterate m).quasiMeasurePreserving.ae h
  filter_upwards [ae_frequent_visits hF hS hpos,hall] with y hey hy
  obtain ⟨m,hm⟩ := hey.exists
  let c := ((J:ℝ)^m + 1) * C
  let s := (4*((L:ℝ)^m + 1))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hsp : 0 < s := by unfold s; positivity
  refine ⟨c,hc,s,hsp,?_⟩
  filter_upwards [hy m hm] with n hn
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (scale_pos _ _).le) (hn.trans ?_)
  · rw [hs.iterate_right _ _, measureReal_def, measureReal_def,
      ← (hT.iterate m).measure_preimage (s := ball (T^[m] (π y)) (scale (-χ) n / 4))
        measurableSet_ball.nullMeasurableSet]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro x hx
    have hm' := (hL.iterate m).dist_le_mul_of_le (mem_ball.mp hx).le
    rw [NNReal.coe_pow] at hm'
    change dist (T^[m] x) (T^[m] (π y)) ≤ (L:ℝ)^m * (s*scale (-χ) n) at hm'
    have he : 4*((L:ℝ)^m+1)*(s*scale (-χ) n) = scale (-χ) n := by
      rw [←mul_assoc, show _ * s = 1 from mul_inv_cancel₀ (by positivity),one_mul]
    apply mem_ball.mpr
    change dist (T^[m] x) (T^[m] (π y)) < scale (-χ) n / 4
    linarith only [hm',he,mul_pos hsp (scale_pos (-χ) n)]
  rw [measureReal_def, measureReal_def,
    ← (hF.toMeasurePreserving.iterate m).measure_preimage measurableSet_ball.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro w hw
  have hw' := (hJ.iterate m).dist_le_mul_of_le (mem_ball.mp hw).le
  have hi : Function.LeftInverse F.symm F := F.symm_apply_apply
  rw [hi.iterate m w,hi.iterate m y,NNReal.coe_pow] at hw'
  change dist w y ≤ (J:ℝ)^m * (C*scale (-χ) n) at hw'
  apply mem_ball.mpr
  unfold c
  linarith only [hw',mul_pos hC (scale_pos (-χ) n)]

end InvariantGraphs.TwoSided.Counting
