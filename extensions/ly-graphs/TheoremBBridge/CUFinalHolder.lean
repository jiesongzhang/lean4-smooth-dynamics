import TheoremBBridge.CUFinal
import TheoremBBridge.CUFinalPower

/-!
# The sharp leafwise Hölder exponent on the flat torus

The estimate for smaller exponents holds on the intrinsic balls of
the fast leaves. The obstruction for every larger exponent already
holds for the ambient pointwise Hölder condition. Taking exponent one
also excludes pointwise Lipschitz regularity.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open scoped Topology Manifold ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.RealPlane

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

open FlatTorus ProjectiveModel ProjectiveBundle

set_option maxHeartbeats 2200000 in
theorem theoremD_holder (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hA : ∀ z ∈ spectrum ℂ (A.val.map (Int.cast : ℤ → ℂ)), ‖z‖ ≠ 1) :
    let B := HyperbolicBlock.ofGL A hA
    ∃ ε > (0 : ℝ), ∀ f : Space ≃ₘ^2⟮I(3), I(3)⟯ Space,
      firstJet f ∈ Metric.ball (firstJet (product B)) ε →
      ∃! L : Fin 3 → ∀ x : Space, Submodule ℝ (TangentSpace I(3) x),
        ∃ hL : ∀ i, InvariantTangentLine 3 f (L i),
          ∀ (μ : Measure Space) [IsProbabilityMeasure μ], RateWindow μ f L ∧
            (Ergodic f μ → μ ≪ FlatTorus.lebesgue → lineExponent 3 μ f (L 1) ≠ 0 →
              let χ := lineExponent 3 μ f (L 1)
              let c := |χ|
              let a := if 0 < χ then lineExponent 3 μ f (L 2) else |lineExponent 3 μ f (L 0)|
              let T := if 0 < χ then f else f.symm
              let φ := FlatTorus.frame.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)
              let κ := 1 - c/a
              1/2 < κ ∧ κ < 1 ∧
              ∀ᵐ x ∂μ,
                (∀ K : Set ℝ, K ⊆ Ioo c a → IsCompact K → SharpLeafExponent T.toEquiv φ x K κ) ∧
                (∀ β : ℝ, κ < β → ∀ C : ℝ, 0 ≤ C →
                  ∃ᶠ y in 𝓝[≠] x, C * dist x y ^ β < dist (φ x) (φ y))) := by
  intro B
  obtain ⟨ε,hε,H⟩ := theoremD_final A hA
  refine ⟨ε,hε,?_⟩
  intro f hf
  obtain ⟨L,⟨hL,_,_,_,h⟩,_⟩ := H f hf
  refine ⟨L,⟨hL,?_⟩,?_⟩
  · intro μ hμ
    obtain ⟨hw,hd⟩ := h μ
    refine ⟨hw,?_⟩
    intro he hv hn
    obtain ⟨hc,ha,_,_,hang,_⟩ := hd he hv hn
    exact power_of_angular_limit hc ha
      (observed_le_two (f := C1PlusHolderDiffeo.ofContMDiffTwo f) FlatTorus.frame (hL 1)) hang
  rintro K ⟨hK,hk⟩
  exact RateWindow.unique f hK hL (hk FlatTorus.lebesgue).1 (h FlatTorus.lebesgue).1

end
end LedrappierYoung.Vertical
