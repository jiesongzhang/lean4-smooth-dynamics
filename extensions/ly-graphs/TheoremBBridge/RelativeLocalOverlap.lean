import TheoremBBridge.AmbientPadded

/-!
# Upper ball masses relative to the base

Use the padded three-observation estimate without replacing the
ordinary base ball by a power of its radius.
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


variable {A B : Label Y} {a b u v : ℝ} {s t : ℕ → ℝ}

theorem mass_upper_overlap (hp : MeasurePreserving π ν μ) (hl : LipschitzWith L π)
    (hD : ProjectedCost ν F (D.pull π hp.measurable))
    (hE : ProjectedCost ν F.symm (E.pull π hp.measurable))
    (ht : Ergodic F ν) (hi : Ergodic F.symm ν)
    (hS : MeasurableSet S) (hm : HasMesh X)
    (p q : Block Y) (hχ : 0 < χ) (hs' : HasRate s (-χ)) (ht' : HasRate t (-χ))
    (H : LeafOverlap ν S A (centeredWord ht.measurable p.meas) (scale (-χ)) s)
    (G : LeafOverlap ν S B (centeredWord hi.measurable q.meas) (scale (-χ)) t)
    (ha : ∀ᵐ x ∂ν, HasLocalDimension (A.law ν x) x a)
    (hb : ∀ᵐ x ∂ν, HasLocalDimension (B.law ν x) x b)
    (hu : ∀ᵐ x ∂μ, HasLocalDimension (D.law μ x) x u)
    (hv : ∀ᵐ x ∂μ, HasLocalDimension (E.law μ x) x v)
    (he : e < (a-u)+(b-v)) :
    ∃ K > 0, ∀ᵐ y ∂ν, y ∈ S → ∀ᶠ n in atTop,
      ν.real (ball y (scale (-χ) n / 2)) ≤ μ.real (ball (π y) (K * scale (-χ) n)) *
        scale (e * -χ) n := by
  obtain ⟨K,hK,hw⟩ := projected_padded hp hl hD hE ht hi hS p q hm (fun n => scale_pos (-χ) n)
  refine ⟨K,hK,?_⟩
  filter_upwards [hw,H.upper hS,G.upper hS,ha,hb,hp.quasiMeasurePreserving.ae hu,
    hp.quasiMeasurePreserving.ae hv]
    with x hx hU hV hax hbx hux hvx hxS
  obtain ⟨w,hw',hh⟩ := hx hxS
  have hr := hw'.mul ((HasExponent.hasRate hux hχ (scale_rate _)).mul
    (HasExponent.hasRate hvx hχ (scale_rate _)))
  have h₁ := loss_rate.mul (HasExponent.hasRate hax hχ hs')
  have h₂ := loss_rate.mul (HasExponent.hasRate hbx hχ ht')
  have h := (loss_rate.mul (h₁.mul h₂)).div hr
  have hle : 0+(0+a*(-χ)+(0+b*(-χ)))-(0+(u*(-χ)+v*(-χ))) < e * -χ := by
    linarith only [mul_lt_mul_of_neg_right he (neg_lt_zero.mpr hχ)]
  filter_upwards [hh,hU hxS,hV hxS,hr.1,h₁.1,rate_le_scale h hle]
    with n hn hu' hv' hp' h₁n h₂n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂n measureReal_nonneg)
  rw [←mul_div_assoc]
  apply (le_div_iff₀' hp').mpr
  refine hn.trans ?_
  rw [mul_comm (μ.real _), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hu' (mul_le_mul_of_nonneg_right hv' measureReal_nonneg)
      (mul_nonneg measureReal_nonneg measureReal_nonneg) h₁n.le) (loss_pos n).le

end InvariantGraphs.TwoSided.Counting
