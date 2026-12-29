import TheoremBBridge.CUFinal
import TheoremBBridge.ArcUnitField
import TheoremBBridge.ArcUnitSigns

/-!
# Theorem D with the angle on an open interval of signed arclengths

For positive center exponent, use strong unstable arcs. For negative
center exponent, use strong stable arcs. Both families and a continuous
unit center field exist before choosing a measure. For each admissible
arc family the limit holds on one full set for all choices of signs of
the center representatives. The oscillation involves no spectral cutoff.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open scoped Topology Manifold ContDiff MeasureTheory ENNReal NNReal InnerProductSpace
open RenormalisationCLT.Pesin InvariantGraphs
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking
open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.RealPlane

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ,E(d))

open FlatTorus ProjectiveModel ProjectiveBundle

set_option maxHeartbeats 3200000 in
theorem theoremD_arc_length (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hA : ∀ z ∈ spectrum ℂ (A.val.map (Int.cast : ℤ → ℂ)), ‖z‖ ≠ 1) :
    let B := HyperbolicBlock.ofGL A hA
    ∃ ε > (0 : ℝ), ∀ f : Space ≃ₘ^2⟮I(3), I(3)⟯ Space,
      firstJet f ∈ Metric.ball (firstJet (product B)) ε →
      ∃! L : Fin 3 → ∀ x : Space, Submodule ℝ (TangentSpace I(3) x),
        ∃ hL : ∀ i, InvariantTangentLine 3 f (L i),
          (∃ E, Nonempty (LineFrame FlatTorus.frame (C1PlusHolderDiffeo.ofContMDiffTwo f) E L)) ∧
          (∃ v : Space → E(3), Continuous v ∧
            ∀ y, ‖v y‖ = 1 ∧ FlatTorus.frame.q y (v y) ∈ L 1 y) ∧
          (∃ u s : Space → ℝ → Space,
            Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) u (L 2)) ∧
            Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) s (L 0)) ∧
            Continuous (fun q : Space × ℝ => u q.1 q.2) ∧
            Continuous (fun q : Space × ℝ => s q.1 q.2)) ∧
          ∀ (μ : Measure Space) [IsProbabilityMeasure μ], RateWindow μ f L ∧
            (Ergodic f μ → μ ≪ FlatTorus.lebesgue → lineExponent 3 μ f (L 1) ≠ 0 →
              let χ := lineExponent 3 μ f (L 1)
              let c := |χ|
              let a := if 0 < χ then lineExponent 3 μ f (L 2) else |lineExponent 3 μ f (L 0)|
              let T := if 0 < χ then f else f.symm
              let i : Fin 3 := if 0 < χ then 2 else 0
              let φ := graph (f := f.toEquiv) RealPlane.direction (hL 1)
              letI : IsProbabilityMeasure (μ.map φ) :=
                (Measure.isProbabilityMeasure_map_iff
                  (torus_projective.bundle.graph_continuous (f := f.toEquiv)
                    (hL 1)).measurable.aemeasurable).mpr inferInstance
              0 < c ∧ 2 * c < a ∧
              ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
              ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
              (∀ γ : Space → ℝ → Space, StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo T) γ (L i) →
                ∀ᵐ x ∂μ, ∀ v : Space → E(3), (∀ y, ‖v y‖ = 1 ∧ FlatTorus.frame.q y (v y) ∈ L 1 y) →
                  let osc := fun r => sSup ((fun s => Real.arccos |⟪v x,v (γ x s)⟫_ℝ|) '' Ioo (-r) r)
                  (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < osc r) ∧
                    Tendsto (fun r => Real.log (osc r) / Real.log r) (𝓝[>] 0) (𝓝 (1 - c/a))) ∧
              (∀ β : ℝ, IsContMDiffHolder I(3) I(3) 2 β f → 0 < β → β ≤ 1 →
                StrictCenterResult (μ.map φ) (torus_projective.one.diffeo T).toHomeomorph.toMeasurableEquiv a c ∧
                IntrinsicCenterLaw (μ.map φ) (torus_projective.one.diffeo T).toEquiv a c)) := by
  intro B
  obtain ⟨ε,hε,H⟩ := theoremD_final A hA
  refine ⟨ε,hε,?_⟩
  intro f hf
  obtain ⟨L,⟨hL,hE,⟨_,hcirc,_⟩,⟨u,s,Du,Ds,cu,cs,_,_⟩,h⟩,_⟩ := H f hf
  refine ⟨L,⟨hL,hE,hcirc.continuous_unit,⟨u,s,Du,Ds,cu,cs⟩,?_⟩,?_⟩
  · intro μ hμ
    obtain ⟨hw,hd⟩ := h μ
    refine ⟨hw,?_⟩
    intro he hv hn
    obtain ⟨hc,ha,hg,hb,ho,hi⟩ := hd he hv hn
    exact ⟨hc,ha,hg,hb,FlatTorus.frame.arc_length_of_intrinsic f he hL hw hn ho,hi⟩
  rintro K ⟨hK,_,_,_,hk⟩
  exact RateWindow.unique f hK hL (hk FlatTorus.lebesgue).1 (h FlatTorus.lebesgue).1

end
end LedrappierYoung.Vertical
