import TheoremDFlatModel
import TheoremDAngle
import TheoremBBridge.RealProjectiveModel
import TheoremBBridge.TorusWindow
import TheoremBBridge.SlopeConstruct

/-!
# Theorem D for a hyperbolic toral automorphism times the identity

The input is an integral unimodular block satisfying the trace test.
The torus, the five-dimensional projective manifold, their metrics, and
the unperturbed diffeomorphism are fixed constructions. One neighborhood
works for both signs, and the splitting is chosen before the probability.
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

set_option maxHeartbeats 2800000 in
theorem torus_projective :
    ProjectiveModel 5 3 2 (RealPlane.base (M := Space)) RealPlane.direction :=
  RealPlane.model contMDiff_frame contMDiff_inv_frame

set_option maxHeartbeats 4200000 in
theorem theoremD_product (A : HyperbolicBlock) :
    ∃ ε > (0 : ℝ), ∀ f : Space ≃ₘ^2⟮I(3), I(3)⟯ Space, Near A f ε →
      ∃ (L : Fin 3 → ∀ x : Space, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        (∃ E, Nonempty (LineFrame FlatTorus.frame (C1PlusHolderDiffeo.ofContMDiffTwo f) E L)) ∧
        ∀ (μ : Measure Space) [IsProbabilityMeasure μ], RateWindow μ f L ∧
          (Ergodic f μ → μ ≪ (μH[(3 : ℝ)] : Measure Space) →
            (0 < lineExponent 3 μ f (L 1) → torus_projective.PositiveConclusion FlatTorus.frame μ f hL) ∧
            (lineExponent 3 μ f (L 1) < 0 → torus_projective.NegativeConclusion FlatTorus.frame μ f hL)) := by
  obtain ⟨hΓ,b,r,hA,hu,hs,hc,hf⟩ := FlatTorus.data A
  obtain ⟨ε,hε,h⟩ := torus_projective.theoremD_flat_model FlatTorus.frame cover b (A.model periods)
    hΓ r hA hu hs hc hf 1 one_pos
  refine ⟨ε,hε,?_⟩
  intro f hnear
  obtain ⟨h₀,h₁⟩ := (near_iff A f ε).mp hnear
  obtain ⟨L,hL,_,_,_,_,_,_,_,_,_,H⟩ := h f h₀ h₁
  refine ⟨L,hL,?_,H⟩
  have hw := (H (Measure.dirac (0 : Space))).1
  exact FlatTorus.frame.exists_lineFrame (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
    hL hw.hs (fun x => (hw.hu x).le) hw.hsep

end
end LedrappierYoung.Vertical
