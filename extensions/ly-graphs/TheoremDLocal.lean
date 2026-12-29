import TheoremBBridge.CUFinal
import TheoremBBridge.LocalDensity
import TheoremBBridge.GraphBound

/-!
# Theorem D in open regions and at typical pairs of nearby points

The angular estimate here uses the full base ball. For almost every
center the relative mass of violations of a supercritical Hölder
estimate tends to one. Any lower dimension bound d > 3 for the graph
measure gives the cutoff 3/d. This is a sufficient cutoff and need
not be the sharp exponent along an individual fast leaf.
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
theorem theoremD_local (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hA : ∀ z ∈ spectrum ℂ (A.val.map (Int.cast : ℤ → ℂ)), ‖z‖ ≠ 1) :
    let B := HyperbolicBlock.ofGL A hA
    ∃ ε > (0 : ℝ), ∀ f : Space ≃ₘ^2⟮I(3), I(3)⟯ Space,
      firstJet f ∈ Metric.ball (firstJet (product B)) ε →
      ∃! L : Fin 3 → ∀ x : Space, Submodule ℝ (TangentSpace I(3) x),
        ∃ hL : ∀ i, InvariantTangentLine 3 f (L i),
          (∃ E, Nonempty (LineFrame FlatTorus.frame (C1PlusHolderDiffeo.ofContMDiffTwo f) E L)) ∧
          ∀ (μ : Measure Space) [IsProbabilityMeasure μ], RateWindow μ f L ∧
            (Ergodic f μ → μ ≪ FlatTorus.lebesgue → lineExponent 3 μ f (L 1) ≠ 0 →
              let χ := lineExponent 3 μ f (L 1)
              let c := |χ|
              let a := if 0 < χ then lineExponent 3 μ f (L 2) else |lineExponent 3 μ f (L 0)|
              let φ := graph (f := f.toEquiv) RealPlane.direction (hL 1)
              0 < c ∧ 2 * c < a ∧
              ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
              (∀ S : Set Space, 0 < μ S →
                ENNReal.ofReal 3 < dimH (φ '' S) ∧ μH[(3 : ℝ)] (φ '' S) = ⊤) ∧
              (∀ U : Set Space, IsOpen U → 0 < μ U →
                ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (φ '' U)) ∧
              (∀ V : Set (Total Space), IsOpen V → 0 < μ.map φ V →
                ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ ∩ V)) ∧
              (∀ d : ℝ, 3 < d → ENNReal.ofReal d ≤ lowerHD (μ.map φ) →
                ∀ᵐ x ∂μ, ∀ v : Space → E(3),
                  (∀ y, ‖v y‖ = 1 ∧ FlatTorus.frame.q y (v y) ∈ L 1 y) →
                  ∀ β : ℝ, 3 / d < β → ∀ C : ℝ,
                    Tendsto (angularFailure μ v x β C) (𝓝[>] 0) (𝓝 1))) := by
  intro B
  obtain ⟨ε,hε,H⟩ := theoremD_final A hA
  refine ⟨ε,hε,?_⟩
  intro f hf
  obtain ⟨L,⟨hL,hE,_,_,h⟩,_⟩ := H f hf
  refine ⟨L,⟨hL,hE,?_⟩,?_⟩
  · intro μ hμ
    obtain ⟨hw,hd⟩ := h μ
    refine ⟨hw,?_⟩
    intro he hv hn
    obtain ⟨hc,ha,hg,_,ho,_⟩ := hd he hv hn
    have hφ := torus_projective.bundle.graph_continuous (f := f.toEquiv) (hL 1)
    have hbox := local_box_of_angle f hL hE hv hc ha ho
    refine ⟨hc,ha,hg,fun _ hs => infinite_three_area hφ hg hs,hbox,
      local_box_inter hφ hbox,?_⟩
    intro d hd hdim
    obtain ⟨K,hK,hcomp⟩ := graph_bound f hL hE
    have hangle := angular_failure_of_gain hφ hd hdim hK hcomp
    filter_upwards [hangle] with x hx v hv'
    apply hx v
    intro y
    refine (chordAngle_bounds _ dist_nonneg (observed_le_two
      (f := C1PlusHolderDiffeo.ofContMDiffTwo f) FlatTorus.frame (hL 1) x y)).1.trans_eq ?_
    exact observed_eq_arccos (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
      FlatTorus.frame (hL 1) x y _ _ (hv' x).1 (hv' y).1 (hv' x).2 (hv' y).2
  rintro K ⟨hK,_,hk⟩
  exact RateWindow.unique f hK hL (hk FlatTorus.lebesgue).1 (h FlatTorus.lebesgue).1

end
end LedrappierYoung.Vertical
