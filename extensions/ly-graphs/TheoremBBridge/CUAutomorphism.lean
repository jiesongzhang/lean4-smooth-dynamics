import TheoremDProduct
import TheoremBBridge.CUCanonical
import TheoremBBridge.CUTorusSplit

/-!
# Spectral formulation of Theorem D

The integral automorphism may be specified by its complex spectrum.
The neighborhood is a uniform ball of first jets. The three invariant
lines are unique even when comparing different probability measures.
The absolute continuity assumption uses Lebesgue probability on the torus.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open scoped Topology Manifold ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.RealPlane

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

open FlatTorus ProjectiveModel

set_option maxHeartbeats 4200000 in
theorem theoremD_GL (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hA : ∀ z ∈ spectrum ℂ (A.val.map (Int.cast : ℤ → ℂ)), ‖z‖ ≠ 1) :
    ∃ ε > (0 : ℝ), ∀ f : Space ≃ₘ^2⟮I(3), I(3)⟯ Space,
      firstJet f ∈ Metric.ball (firstJet (product (HyperbolicBlock.ofGL A hA))) ε →
      ∃! L : Fin 3 → ∀ x : Space, Submodule ℝ (TangentSpace I(3) x),
        ∃ hL : ∀ i, InvariantTangentLine 3 f (L i),
          (∃ E, Nonempty (LineFrame FlatTorus.frame (C1PlusHolderDiffeo.ofContMDiffTwo f) E L)) ∧
          ∀ (μ : Measure Space) [IsProbabilityMeasure μ], RateWindow μ f L ∧
            (Ergodic f μ → μ ≪ lebesgue →
              (0 < lineExponent 3 μ f (L 1) → torus_projective.PositiveConclusion FlatTorus.frame μ f hL) ∧
              (lineExponent 3 μ f (L 1) < 0 → torus_projective.NegativeConclusion FlatTorus.frame μ f hL)) := by
  obtain ⟨ε,hε,H⟩ := theoremD_product (HyperbolicBlock.ofGL A hA)
  refine ⟨ε,hε,?_⟩
  intro f h
  obtain ⟨L,hL,hs,hμ⟩ := H f ((near_iff_firstJet _ _ _).mpr h)
  refine ⟨L,⟨hL,hs,?_⟩,?_⟩
  · intro μ inst
    exact ⟨(hμ μ).1,fun he hv => (hμ μ).2 he ((ac_iff μ).mpr hv)⟩
  rintro K ⟨hK,_,hk⟩
  exact RateWindow.unique f hK hL (hk lebesgue).1 (hμ lebesgue).1

end
end LedrappierYoung.Vertical
