import TheoremBBridge.AmbientUpper

/-!
# Ergodicity identifies the two Hausdorff dimensions of a measure

The union of the backward translates of any positive Borel set has
full measure. Each translate has Hausdorff dimension at most that of
the original set. This argument says nothing about exact dimensionality.
-/

open MeasureTheory Set ErgodicTheory.Multifractal
open SmoothDynamics.PesinBlocks SmoothDynamics.GraphDimension
open scoped NNReal

namespace LedrappierYoung

theorem ergodic_dimension {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X ≃ X} {K : ℝ≥0}
    (ht : Ergodic T μ) (hi : LipschitzWith K T.symm) :
    measureDimH μ = lowerHD μ := by
  refine le_antisymm (le_iInf fun S => le_iInf₂ fun hS hs => ?_) (lowerHD_le_measureDimH μ)
  let D := ⋃ n : ℕ, T.symm^[n] '' S
  have hl : Function.LeftInverse T.symm T := T.symm_apply_apply
  have hd : μ Dᶜ = 0 := by
    refine ae_iff.mp (show ∀ᵐ x ∂μ, x ∈ D from ?_)
    filter_upwards [ae_frequent_visits ht hS hs] with x hx
    obtain ⟨m, hm⟩ := hx.exists
    exact mem_iUnion_of_mem m ⟨_, hm, hl.iterate m x⟩
  refine (show measureDimH μ ≤ dimH D from iInf₂_le D hd).trans ?_
  rw [show D = ⋃ n : ℕ, T.symm^[n] '' S from rfl, dimH_iUnion]
  exact iSup_le fun n => (hi.iterate n).dimH_image_le S

end LedrappierYoung
