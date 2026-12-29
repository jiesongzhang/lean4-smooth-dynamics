import TheoremBBridge.RelativeLocalCover
import TheoremBBridge.AmbientCombine

/-!
# The lower dimension estimate as a relative ball inequality

No regularity of the dynamics downstairs is needed after constructing
the projected terminal labels and the finite meshes.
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


variable {A B : Label Y} {a b u v : ℝ} {J R : ℝ≥0}

theorem relative_mass_upper {a' b' a₀ b₀ : ℝ}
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
    (hv : ∀ᵐ x ∂μ, HasLocalDimension (E.law μ x) x v) :
    ∀ e < (a-u)+(b-v), ∀ᵐ y ∂ν, ∃ K > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ν.real (ball y r) ≤ μ.real (ball (π y) (K*r)) * r ^ e := by
  intro e he
  obtain ⟨d,hed,hd⟩ := exists_between he
  obtain ⟨c,hdc,hc⟩ := exists_between hd
  apply relative_upper_cover hp.measurable hed
  intro S hS hμ
  obtain ⟨p,U,s,hU,hu₀,hu',hs,h₁⟩ := H.overlap G hab ht hl hS hμ
  obtain ⟨q,V,t,hV,hv₀,hv',htv,h₂⟩ := H'.overlap G' hab' hi hj hu₀ hu'
  obtain ⟨_,h₃,h₄⟩ := h₁ V hV (min s t) (min_le_left _ _)
  obtain ⟨_,h₅,h₆⟩ := h₂ V (Subset.refl V) (min s t) (min_le_right _ _)
  obtain ⟨K,hK,h⟩ := mass_upper_overlap hp hr hD hE ht hi hv₀ hm p q (lt_min hs htv)
    h₃ h₅ h₄ h₆ ha hb hu hv hc
  refine ⟨V,hV.trans hU,hv₀,hv',?_⟩
  filter_upwards [h] with y hy hyV
  refine relative_upper_radii (half_pos zero_lt_one) hK (lt_min hs htv) hdc ?_
  filter_upwards [hy hyV] with n hn
  rw [one_div,inv_mul_eq_div]
  exact hn

end InvariantGraphs.TwoSided.Counting
