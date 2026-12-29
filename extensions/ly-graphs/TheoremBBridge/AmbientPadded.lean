import TheoremBBridge.AmbientTripleBall
import SmoothDynamics.ConditionalTransport

/-!
# Padding the projected test

At every scale, one member of a fixed finite family of meshes contains
the target ball around the sampled centre. All members satisfy the
likelihood estimate simultaneously, with zero exponential loss.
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

private theorem finite_selection {k : ℕ} {w : Fin k → ℕ → ℝ} (hw : ∀ i, HasRate (w i) 0)
    (i : ℕ → Fin k) : HasRate (fun n => w (i n) n) 0 := by
  constructor
  · filter_upwards [eventually_all.mpr fun j => (hw j).1] with n hn
    exact hn (i n)
  apply tendsto_def.mpr
  intro U hU
  filter_upwards [eventually_all.mpr fun j => (hw j).2.eventually (eventually_mem_set.mpr hU)]
    with n hn
  exact hn (i n)

private def lift_test (hp : Measurable π) (B : Block X) : Block Y :=
  ⟨B.I, inferInstance, inferInstance, inferInstance, B.read ∘ π, B.meas.comp hp⟩

omit [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] in
private theorem padded_mass [StandardBorelSpace X] [StandardBorelSpace Y] (hp : Measurable π)
    {A : Label X} {y : Y} (h : (law ν (A.l ∘ π) y).map π = law μ A.l (π y))
    {B : Block X} {r : ℝ} (hb : ∀ z, dist z (π y) < r → B.read z = B.read (π y)) :
    (A.law μ (π y)).real (ball (π y) r) ≤ (lift_test hp B).mass (A.l ∘ π) ν y := by
  change (law μ A.l (π y)).real _ ≤ _
  rw [← h]
  refine (measureReal_mono (show ball (π y) r ⊆ B.cell (π y) from
    fun z hz => hb z (mem_ball.mp hz))).trans_eq ?_
  exact map_measureReal_apply hp (B.meas (measurableSet_singleton _))

theorem projected_padded (hp : MeasurePreserving π ν μ) (hl : LipschitzWith L π)
    (hD : ProjectedCost ν F (D.pull π hp.measurable))
    (hE : ProjectedCost ν F.symm (E.pull π hp.measurable))
    (ht : Ergodic F ν) (hi : Ergodic F.symm ν)
    (hS : MeasurableSet S) (p q : Block Y) (hm : HasMesh X)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    let P := centeredWord ht.measurable p.meas
    let Q := centeredWord hi.measurable q.meas
    ∃ K > 0, ∀ᵐ x ∂ν, x ∈ S → ∃ w : ℕ → ℝ, HasRate w 0 ∧ ∀ᶠ n in atTop,
      w n * ((D.law μ (π x)).real (ball (π x) (r n)) *
        (E.law μ (π x)).real (ball (π x) (r n))) * ν.real (ball x (r n / 2)) ≤
      loss n * (ν.real (seen S (P n) (r n) x) * (ν.real (seen S (Q n) (r n) x) *
        μ.real (ball (π x) (K * r n)))) := by
  intro P Q
  obtain ⟨K,hK,k,h⟩ := hm
  obtain ⟨B,hB,hpad⟩ := h r hr
  let C (i : Fin k) (n : ℕ) := lift_test hp.measurable (B i n)
  have all := ae_all_iff.mpr fun i => projected_ball hp hl hD hE ht hi hS p q (C i) hr
    (K := K) (fun n x y he => hB i n (π x) (π y) he)
  refine ⟨K + L + 1, by positivity, ?_⟩
  filter_upwards [all, SmoothDynamics.ConditionalTransport.ae_map_law hp D.meas,
    SmoothDynamics.ConditionalTransport.ae_map_law hp E.meas] with x hx hd he hxs
  choose w hw hw' using fun i => hx i hxs
  choose i hi' using fun n => hpad n (π x)
  have hrate := finite_selection hw i
  refine ⟨_,hrate,?_⟩
  filter_upwards [hrate.1, eventually_all.mpr hw'] with n hn hn'
  refine le_trans ?_ (hn' (i n))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (padded_mass (A := D) hp.measurable hd (hi' n))
      (padded_mass (A := E) hp.measurable he (hi' n)) measureReal_nonneg measureReal_nonneg)
    hn.le) measureReal_nonneg

end InvariantGraphs.TwoSided.Counting
