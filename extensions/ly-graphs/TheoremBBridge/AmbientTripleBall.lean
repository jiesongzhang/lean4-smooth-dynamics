import TheoremBBridge.AmbientTriple

/-!
# The target ball as a third observation

The first two labels record the words observed near the centre. The
third label controls only the distance in the target. The reference
law consists of three independent copies of the extension measure.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν]
    {F : Y ≃ Y} {π : Y → X} {K χ d e : ℝ} {L : ℝ≥0} {S : Set Y}
    {D E : Label X} {p q : Block Y} {P Q C : ℕ → Block Y}

theorem projected_incidence (hp : MeasurePreserving π ν μ) (hl : LipschitzWith L π)
    (hS : MeasurableSet S) (P Q C : ℕ → Block Y) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hc : ∀ n x y, (C n).read x = (C n).read y → dist (π x) (π y) ≤ K * r n) :
    ∀ᵐ x ∂ν, x ∈ S → ∀ᶠ n in atTop,
      (ν.real ((P n).cell x) * (ν.real ((Q n).cell x) * ν.real ((C n).cell x)) /
        ν.real (((P n).pair ((Q n).pair (C n))).cell x)) * ν.real (ball x (r n / 2)) ≤
      loss n * (ν.real (seen S (P n) (r n) x) * (ν.real (seen S (Q n) (r n) x) *
        μ.real (ball (π x) ((K + L + 1) * r n)))) := by
  let A n := seen S (P n) (r n)
  let B n := seen S (Q n) (r n)
  let Z := Y × (Y × Y)
  let V n x := ball (π x) ((K + L + 1) * r n)
  let R (n : ℕ) (x : Y) : Set Z := A n x ×ˢ (B n x ×ˢ (π ⁻¹' V n x))
  let W n := (P n).pair ((Q n).pair (C n))
  let p' n (z : Z) : (W n).I := ((P n).read z.1, (Q n).read z.2.1, (C n).read z.2.2)
  have HI : Incidence S (fun n => (W n).read) p' R r
      (fun _ => diam (univ : Set Y) + 1) := by
    refine ⟨hS, fun n => (W n).meas, fun n =>
      ((P n).meas.comp measurable_fst).prodMk
        (((Q n).meas.comp (measurable_fst.comp measurable_snd)).prodMk
          ((C n).meas.comp (measurable_snd.comp measurable_snd))), ?_, ?_,
      .of_forall fun _ _ _ _ _ _ _ _ => lt_add_of_le_of_pos
        (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) zero_lt_one⟩
    · intro n
      have h₁ : Measurable fun t : Y × Z => (t.1, t.2.1) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have h₂ : Measurable fun t : Y × Z => (t.1, t.2.2.1) :=
        measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have h₃ : Measurable fun t : Y × Z => dist (π t.2.2.2) (π t.1) :=
        (hp.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).dist
          (hp.measurable.comp measurable_fst)
      exact (h₁ (seen_joint S (P n) (r n))).inter ((h₂ (seen_joint S (Q n) (r n))).inter
        (measurableSet_lt h₃ measurable_const))
    refine .of_forall fun n x _ z hz hd y he => ?_
    refine ⟨⟨z,hz,hd,congrArg Prod.fst he⟩, ⟨z,hz,hd,congrArg Prod.fst (congrArg Prod.snd he)⟩,
      mem_ball.mpr ?_⟩
    have h₁ := hc n y.2.2 z (congrArg Prod.snd (congrArg Prod.snd he))
    have h₂ : dist (π z) (π x) ≤ L * r n := hl.dist_le_mul_of_le hd.le
    change dist (π y.2.2) (π x) < (K + L + 1) * r n
    linarith only [h₁, h₂, hr n, dist_triangle (π y.2.2) (π z) (π x)]
  filter_upwards [HI.lower (σ := ν) (τ := ν.prod (ν.prod ν))] with x hx hxs
  filter_upwards [hx hxs] with n hn
  have he : p' n ⁻¹' {(W n).read x} = (P n).cell x ×ˢ ((Q n).cell x ×ˢ (C n).cell x) := by
    ext y
    change ((P n).read y.1, (Q n).read y.2.1, (C n).read y.2.2) =
      ((P n).read x, (Q n).read x, (C n).read x) ↔
      (P n).read y.1 = (P n).read x ∧ (Q n).read y.2.1 = (Q n).read x ∧
      (C n).read y.2.2 = (C n).read x
    simp only [Prod.mk.injEq]
  have hv : ν (π ⁻¹' V n x) = μ (V n x) :=
    hp.measure_preimage measurableSet_ball.nullMeasurableSet
  unfold ratio at hn
  rw [he] at hn
  simp only [R, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, hv] at hn
  exact hn

theorem projected_ball (hp : MeasurePreserving π ν μ) (hl : LipschitzWith L π)
    (hD : ProjectedCost ν F (D.pull π hp.measurable))
    (hE : ProjectedCost ν F.symm (E.pull π hp.measurable))
    (ht : Ergodic F ν) (hi : Ergodic F.symm ν)
    (hS : MeasurableSet S) (p q : Block Y) (C : ℕ → Block Y)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hc : ∀ n x y, (C n).read x = (C n).read y → dist (π x) (π y) ≤ K * r n) :
    let P := centeredWord ht.measurable p.meas
    let Q := centeredWord hi.measurable q.meas
    ∀ᵐ x ∂ν, x ∈ S → ∃ w : ℕ → ℝ, HasRate w 0 ∧ ∀ᶠ n in atTop,
      w n * ((C n).mass (D.l ∘ π) ν x * (C n).mass (E.l ∘ π) ν x) *
        ν.real (ball x (r n / 2)) ≤
      loss n * (ν.real (seen S (P n) (r n) x) * (ν.real (seen S (Q n) (r n) x) *
        μ.real (ball (π x) ((K + L + 1) * r n)))) := by
  intro P Q
  filter_upwards [triple_weight hD hE ht hi p q C, projected_incidence hp hl hS P Q C hr hc]
    with x hx hy hxs
  obtain ⟨w,hw,he⟩ := hx
  refine ⟨w,hw,?_⟩
  filter_upwards [he,hy hxs] with n hn hn'
  exact (mul_le_mul_of_nonneg_right hn measureReal_nonneg).trans hn'

end InvariantGraphs.TwoSided.Counting
