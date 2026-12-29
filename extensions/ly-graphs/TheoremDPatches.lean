import TheoremBBridge.VerticalConnected
import TheoremDNegative
import TheoremBBridge.VerticalSupported
import TheoremBBridge.SlopeGeometry

/-!
# Both signs of Theorem D from local data

The arcs are embedded unit-speed curves with backward inclusion.
Patches are required at arbitrarily small radii over a non-null set
of centers. No uniform Pesin block, conditional measure estimates
or projective entropy assumptions are needed.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking
open ProjectiveBundle

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    [MetricSpace N] [ChartedSpace E(5) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) ∞ N]
    [RiemannianBundle TX(5,N)] [IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)]
    [IsRiemannianManifold I(5) N]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {μ : Measure M} [IsProbabilityMeasure μ] {β t : ℝ}

open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc

namespace ProjectiveModel

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : SmoothFrame 3 M W)
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

variable [FiniteDimensional ℝ W] {arc : M → ℝ → M}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 3500000 in
theorem theoremD_local_endpoint
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (ha : 2 * lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2))
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (D : StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) arc (L 2))
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2))
    (hpatch : HasLocalPatches μ f.toEquiv arc
      (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1))
      (lineExpansion 3 f (L 1)) (lineExponent 3 μ f (L 1)) Y) :
    let φ := graph (f := f.toEquiv) J (hL 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (hL 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := lineExponent 3 μ f (L 2)
    let c := lineExponent 3 μ f (L 1)
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      (∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcOsc f.toEquiv t (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a))) := by
  obtain ⟨G, hG, ⟨B⟩, ⟨patch⟩⟩ :=
    supported_patch (C1PlusHolderDiffeo.ofContMDiffTwo f)
      he hv (hL 2) (hL 1) hc ha hpatch
  exact P.theoremD_endpoint Q f he hv hL hs hc ha hu hsep
    D.parameter (D.unitSpeed (hL 2) (fun x => (hu x).le)) B harc hG patch

set_option maxHeartbeats 3500000 in
theorem theoremD_local
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (hf : IsContMDiffHolder I(3) I(3) 2 β f) (hb : 0 < β) (hb' : β ≤ 1)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (ha : 2 * lineExponent 3 μ f (L 1) < lineExponent 3 μ f (L 2))
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (D : StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) arc (L 2))
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2))
    (hpatch : HasLocalPatches μ f.toEquiv arc
      (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1))
      (lineExpansion 3 f (L 1)) (lineExponent 3 μ f (L 1)) Y) :
    let φ := graph (f := f.toEquiv) J (hL 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (hL 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := lineExponent 3 μ f (L 2)
    let c := lineExponent 3 μ f (L 1)
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      (∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcOsc f.toEquiv t (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a))) ∧
      StrictCenterResult (μ.map φ) (P.one.diffeo f).toHomeomorph.toMeasurableEquiv a c ∧
      IntrinsicCenterLaw (μ.map φ) (P.one.diffeo f).toEquiv a c := by
  let : ConnectedSpace N := P.bundle.connected (f := f.toEquiv) (hL 1)
  obtain ⟨G, hG, ⟨B⟩, ⟨patch⟩⟩ :=
    supported_patch (C1PlusHolderDiffeo.ofContMDiffTwo f)
      he hv (hL 2) (hL 1) hc ha hpatch
  exact P.theoremD_of_lines Q f hf hb hb' he hv hL hs hc ha hu hsep
    D.parameter (D.unitSpeed (hL 2) (fun x => (hu x).le)) B harc hG patch

set_option maxHeartbeats 3500000 in
theorem theoremD_local_negative_endpoint
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hc : lineExponent 3 μ f (L 1) < 0)
    (ha : lineExponent 3 μ f (L 0) < 2 * lineExponent 3 μ f (L 1))
    (hu : ∀ x, lineExpansion 3 f (L 0) x < 1)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (D : StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) arc (L 0))
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2))
    (hpatch : HasLocalPatches μ f.symm.toEquiv arc
      (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1))
      (lineExpansion 3 f.symm (L 1)) |lineExponent 3 μ f (L 1)| Y) :
    let φ := graph (f := f.toEquiv) J (hL 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (hL 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := |lineExponent 3 μ f (L 0)|
    let c := |lineExponent 3 μ f (L 1)|
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      (∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcOsc f.symm.toEquiv t (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a))) := by
  obtain ⟨hei, hiL, _, hci, hai, hu', _, _, he₂⟩ := reverse_lines f he hL hs hc ha hu hsep
  rw [he₂] at hpatch
  obtain ⟨G, hG, ⟨B⟩, ⟨patch⟩⟩ :=
    supported_patch (C1PlusHolderDiffeo.ofContMDiffTwo f.symm)
      hei hv (hiL 2) (hiL 1) hci hai hpatch
  exact P.theoremD_negative_endpoint Q f he hv hL hs hc ha hu hsep
    D.parameter (D.unitSpeed (hiL 2) (fun x => (hu' x).le)) B harc hG patch

set_option maxHeartbeats 3500000 in
theorem theoremD_local_negative
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (hf : IsContMDiffHolder I(3) I(3) 2 β f) (hb : 0 < β) (hb' : β ≤ 1)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hs : ∀ x, lineExpansion 3 f (L 0) x < lineExpansion 3 f (L 1) x)
    (hc : lineExponent 3 μ f (L 1) < 0)
    (ha : lineExponent 3 μ f (L 0) < 2 * lineExponent 3 μ f (L 1))
    (hu : ∀ x, lineExpansion 3 f (L 0) x < 1)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (D : StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) arc (L 0))
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2))
    (hpatch : HasLocalPatches μ f.symm.toEquiv arc
      (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1))
      (lineExpansion 3 f.symm (L 1)) |lineExponent 3 μ f (L 1)| Y) :
    let φ := graph (f := f.toEquiv) J (hL 1)
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff
        (P.bundle.graph_continuous (f := f.toEquiv) (hL 1)).measurable.aemeasurable).mpr
        inferInstance
    let a := |lineExponent 3 μ f (L 0)|
    let c := |lineExponent 3 μ f (L 1)|
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
      ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
      (∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcOsc f.symm.toEquiv t (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a))) ∧
      StrictCenterResult (μ.map φ) (P.one.diffeo f.symm).toHomeomorph.toMeasurableEquiv a c ∧
      IntrinsicCenterLaw (μ.map φ) (P.one.diffeo f.symm).toEquiv a c := by
  let : ConnectedSpace N := P.bundle.connected (f := f.toEquiv) (hL 1)
  obtain ⟨hei, hiL, _, hci, hai, hu', _, _, he₂⟩ := reverse_lines f he hL hs hc ha hu hsep
  rw [he₂] at hpatch
  obtain ⟨G, hG, ⟨B⟩, ⟨patch⟩⟩ :=
    supported_patch (C1PlusHolderDiffeo.ofContMDiffTwo f.symm)
      hei hv (hiL 2) (hiL 1) hci hai hpatch
  exact P.theoremD_negative Q f hf hb hb' he hv hL hs hc ha hu hsep
    D.parameter (D.unitSpeed (hiL 2) (fun x => (hu' x).le)) B harc hG patch

end ProjectiveModel
end
end LedrappierYoung.Vertical
