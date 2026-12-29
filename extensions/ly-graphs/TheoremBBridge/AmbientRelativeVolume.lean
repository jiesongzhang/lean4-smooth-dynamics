import TheoremBBridge.AmbientRelativeTest

/-!
# The volume comparison with a projected coordinate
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


theorem RelativeTest.volume (H : RelativeTest π F S P Q f χ C)
    (hp : MeasurePreserving π ν μ) (hl : LipschitzWith K π)
    (hs : Function.Semiconj π F T) (hs' : Function.Semiconj π F.symm T.symm)
    (hS : MeasurableSet S) (hE : MapsTo π S E)
    (hf : Measurable f) (hb : ∀ y ∈ S, ‖f y‖ ≤ 4)
    (hF : Measurable F) (hI : Measurable F.symm) (ht : Measurable T) (hi : Measurable T.symm)
    (hχ : 0 < χ) (hψ : χ < ψ)
    (hbase : ∀ᶠ n in atTop, ∀ x,
      μ.real (seen E (centeredWord ht p.meas n) (scale (-χ) n/2) x) *
      μ.real (seen E (centeredWord hi q.meas n) (scale (-χ) n/2) x) ≤ scale b n) :
    let P' := extended hp.measurable P p
    let Q' := extended hp.measurable Q q
    ∃ c > 0, ∀ᵐ y ∂ν, y ∈ S → ∀ᶠ n in atTop,
      μ.real (ball (π y) (scale (-χ) n/4)) *
      (ν.real (seen S (centeredWord hF P'.meas n) (scale (-ψ) n) y) *
      ν.real (seen S (centeredWord hI Q'.meas n) (scale (-ψ) n) y) *
      (c * scale (-χ) n ^ m)) ≤ loss n * ν.real (ball y (C * scale (-χ) n)) * scale b n := by
  intro P' Q'
  obtain ⟨ρ,c,hρ,hc,hball⟩ := reference m
  let Z := X × (Y × Y) × V(m)
  let r := scale (-χ)
  let t := scale (-ψ)
  let D n := envelope (m := m) π E (centeredWord ht p.meas n) (centeredWord hi q.meas n) (r n/2)
  let A n := seen S (centeredWord hF P'.meas n) (t n)
  let B n := seen S (centeredWord hI Q'.meas n) (t n)
  let R (n : ℕ) (y : Y) : Set Z :=
    ball (π y) (r n/4) ×ˢ ((A n y ×ˢ B n y) ×ˢ ball (f y) (r n))
  have hR (n : ℕ) : MeasurableSet {v : Y × Z | v.2 ∈ R n v.1} := by
    have h₀ : Measurable fun v : Y × Z => dist v.2.1 (π v.1) :=
      (measurable_fst.comp measurable_snd).dist (hp.measurable.comp measurable_fst)
    have h₁ : Measurable fun v : Y × Z => (v.1, v.2.2.1.1) :=
      measurable_fst.prodMk (measurable_fst.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have h₂ : Measurable fun v : Y × Z => (v.1, v.2.2.1.2) :=
      measurable_fst.prodMk (measurable_snd.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have h₃ : Measurable fun v : Y × Z => dist v.2.2.2 (f v.1) :=
      (measurable_snd.comp (measurable_snd.comp measurable_snd)).dist (hf.comp measurable_fst)
    exact (measurableSet_lt h₀ measurable_const).inter
      (((h₁ (seen_joint S (centeredWord hF P'.meas n) (t n))).inter
        (h₂ (seen_joint S (centeredWord hI Q'.meas n) (t n)))).inter
        (measurableSet_lt h₃ measurable_const))
  have hd : ∀ᶠ n in atTop, (μ.prod ((ν.prod ν).prod ρ)).real (D n) ≤ scale b n :=
    hbase.mono fun n hn => envelope_mass hp ρ hn (scale_pos _ _).le
  have hsub : ∀ᶠ n in atTop, ∀ y ∈ S, R n y ⊆ D n := by
    filter_upwards [eventually_mul_scale_lt (show 0 < 4*(K:ℝ)+1 by positivity)
      (neg_lt_neg hψ)] with n hn y _ z hz
    have hk : K * t n ≤ r n / 4 := by
      unfold t r
      linarith only [hn,scale_pos (-ψ) n]
    exact ⟨projected_seen hs hl hE hz.2.1.1 (mem_ball.mp hz.1) hk,
      projected_seen hs' hl hE hz.2.1.2 (mem_ball.mp hz.1) hk⟩
  have hov : ∀ᶠ n in atTop, ∀ y ∈ S, ∀ z ∈ S,
      ∀ w ∈ R n y, w ∈ R n z → dist z y < C * r n := by
    filter_upwards [H] with n hn y hy z hz w hw hv
    have htr : t n ≤ r n :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hψ.le) (Nat.cast_nonneg _))
    refine hn y hy z hz (extended_match htr hw.2.1.1 hv.2.1.1)
      (extended_match htr hw.2.1.2 hv.2.1.2) ?_ ?_
    · change dist _ _ < 2 * r n
      linarith only [mem_ball.mp hw.2.2,mem_ball.mp hv.2.2,dist_triangle_left (f z) (f y) w.2.2]
    change dist _ _ < 2 * r n
    have hr : 0 < r n := scale_pos _ _
    linarith only [mem_ball.mp hw.1,mem_ball.mp hv.1,dist_triangle_left (π z) (π y) w.1,hr]
  have h := small_support (ν := ν) hS hR (fun _ => envelope_meas hp.measurable)
    (fun n => (scale_pos _ n).le) hd hsub hov
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with y hy hys
  filter_upwards [hy hys, ((scale_rate (-χ)).tendsto_zero
    (neg_lt_zero.mpr hχ)).eventually_le_const zero_lt_one] with n hn h
  rw [← hball _ (hb y hys) _ (scale_pos _ _) h]
  simpa only [R,Z,A,B,r,t,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul] using hn

end InvariantGraphs.TwoSided.Counting
