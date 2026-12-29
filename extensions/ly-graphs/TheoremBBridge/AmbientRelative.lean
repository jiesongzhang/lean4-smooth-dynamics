import TheoremBBridge.AmbientPadded

/-!
# A simultaneous gain over the dimension of a factor

For the very same radii, upper conditional ball estimates on the
extension and lower conditional ball estimates on the factor are used
in the triple incidence inequality. Only a lower Hausdorff dimension
bound is needed on the factor.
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

private theorem projected_radius_rate (hK : 0 < K) (d χ : ℝ) :
    HasRate (fun n => (K * scale (-χ) n) ^ d) (d * -χ) := by
  have h := (hasRate_const (Real.rpow_pos_of_pos hK d)).mul (scale_rate (d * -χ))
  rw [zero_add] at h
  have he : (fun n => (K * scale (-χ) n) ^ d) =
      fun n => K ^ d * scale (d * -χ) n := by
    funext n
    rw [Real.mul_rpow hK.le (scale_pos _ _).le,
      Real.rpow_def_of_pos (scale_pos _ _), scale, Real.log_exp, scale]
    congr 2
    ring
  rw [he]
  exact h

variable {A B : Label Y} {a b u v : ℝ} {s t : ℕ → ℝ}


theorem le_dimH_relative (hp : MeasurePreserving π ν μ) (hl : LipschitzWith L π)
    (hD : ProjectedCost ν F (D.pull π hp.measurable))
    (hE : ProjectedCost ν F.symm (E.pull π hp.measurable))
    (ht : Ergodic F ν) (hi : Ergodic F.symm ν)
    (hS : MeasurableSet S) (hs : 0<ν S) (hm : HasMesh X)
    (p q : Block Y) (hχ : 0 < χ) (hs' : HasRate s (-χ)) (ht' : HasRate t (-χ))
    (H : LeafOverlap ν S A (centeredWord ht.measurable p.meas) (scale (-χ)) s)
    (G : LeafOverlap ν S B (centeredWord hi.measurable q.meas) (scale (-χ)) t)
    (ha : ∀ᵐ x ∂ν, HasLocalDimension (A.law ν x) x a)
    (hb : ∀ᵐ x ∂ν, HasLocalDimension (B.law ν x) x b)
    (hu : ∀ᵐ x ∂μ, HasLocalDimension (D.law μ x) x u)
    (hv : ∀ᵐ x ∂μ, HasLocalDimension (E.law μ x) x v)
    (hd : ENNReal.ofReal d ≤ lowerHD μ) (he : e < d) :
    ENNReal.ofReal (e + (a-u) + (b-v)) ≤ dimH S := by
  obtain ⟨K,hK,hw⟩ := projected_padded hp hl hD hE ht hi hS p q hm (fun n=>scale_pos (-χ) n)
  have htend : Tendsto (fun n=> K * scale (-χ) n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun _ => mul_pos hK (scale_pos _ _)⟩
    simpa using ((scale_rate (-χ)).tendsto_zero (neg_lt_zero.mpr hχ)).const_mul K
  have hvol := SmoothDynamicsErgodic.ae_ball_bound_of_lowerHD hd he
  simp only [probReal_univ, max_self,one_mul] at hvol
  apply le_dimH_of_upper_rate hs hχ
  filter_upwards [hw,H.upper hS,G.upper hS,ha,hb,hp.quasiMeasurePreserving.ae hu,
    hp.quasiMeasurePreserving.ae hv,hp.quasiMeasurePreserving.ae hvol]
    with x hx hU hV hax hbx hux hvx hxv hxS
  obtain ⟨w,hw',hh⟩ := hx hxS
  have hr := hw'.mul ((HasExponent.hasRate hux hχ (scale_rate _)).mul
    (HasExponent.hasRate hvx hχ (scale_rate _)))
  have h₁ := loss_rate.mul (HasExponent.hasRate hax hχ hs')
  have h₂ := loss_rate.mul (HasExponent.hasRate hbx hχ ht')
  have h₃ := projected_radius_rate hK e χ
  have h := (loss_rate.mul (h₁.mul (h₂.mul h₃))).div hr
  rw [show 0+(0+a*(-χ)+(0+b*(-χ)+e*(-χ)))-(0+(u*(-χ)+v*(-χ))) = (e+(a-u)+(b-v)) * -χ by ring] at h
  refine ⟨_, h, ?_⟩
  filter_upwards [hh,hU hxS,hV hxS,htend.eventually hxv,hr.1,h₁.1,h₂.1]
    with n hn hu' hv' hvol' hp' h₁n h₂n
  exact (le_div_iff₀' hp').mpr (hn.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hu' (mul_le_mul hv' hvol' measureReal_nonneg h₂n.le)
      (mul_nonneg measureReal_nonneg measureReal_nonneg) h₁n.le) (loss_pos n).le))

end InvariantGraphs.TwoSided.Counting
