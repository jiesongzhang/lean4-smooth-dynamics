import TheoremDFlat
import TheoremBBridge.VerticalGeometry
import TheoremBBridge.SlopeWindow

/-!
# A single neighbourhood for the two directions of Theorem D

The neighbourhood is fixed before the map, invariant lines, measure,
sign of the centre exponent and strong arcs are chosen. Projective
directions are observed without choosing signs. The transverse height
and the six expansion and Lyapunov inequalities are consequences.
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
    {z : W →L[ℝ] ℝ}

/-- The graph, box dimension and oscillation conclusions in forward time. -/
def PositiveConclusion
    (P : ProjectiveModel 5 3 2 proj J) (μ : Measure M) [IsProbabilityMeasure μ]
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (hL : ∀ i, InvariantTangentLine 3 f (L i)) : Prop :=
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
      (∀ β : ℝ, IsContMDiffHolder I(3) I(3) 2 β f → 0 < β → β ≤ 1 →
        StrictCenterResult (μ.map φ) (P.one.diffeo f).toHomeomorph.toMeasurableEquiv a c ∧
        IntrinsicCenterLaw (μ.map φ) (P.one.diffeo f).toEquiv a c)

/-- The corresponding conclusions for the inverse map when the centre is negative. -/
def NegativeConclusion
    (P : ProjectiveModel 5 3 2 proj J) (μ : Measure M) [IsProbabilityMeasure μ]
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (hL : ∀ i, InvariantTangentLine 3 f (L i)) : Prop :=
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
      (∀ β : ℝ, IsContMDiffHolder I(3) I(3) 2 β f → 0 < β → β ≤ 1 →
        StrictCenterResult (μ.map φ) (P.one.diffeo f.symm).toHomeomorph.toMeasurableEquiv a c ∧
        IntrinsicCenterLaw (μ.map φ) (P.one.diffeo f.symm).toEquiv a c)

/-- The height works for both signs. Each alternative uses disks and
strong arcs only for its own time direction. -/
def WindowConclusion
    (P : ProjectiveModel 5 3 2 proj J) (μ : Measure M) [IsProbabilityMeasure μ]
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (z : W →L[ℝ] ℝ) : Prop :=
  ∃ hz : Transverse Q (L 1) z,
    (0 < lineExponent 3 μ f (L 1) →
      ∀ (arc : M → ℝ → M), StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) arc (L 2) →
      Continuous (fun q : M × ℝ => arc q.1 q.2) →
      ∀ A : FlatLift Q f z, HasImmersedDisks μ
        (A.centerLift (f := C1PlusHolderDiffeo.ofContMDiffTwo f) hz (hL 1)) arc →
      P.PositiveConclusion Q μ f hL) ∧
    (lineExponent 3 μ f (L 1) < 0 →
      ∀ (arc : M → ℝ → M), StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) arc (L 0) →
      Continuous (fun q : M × ℝ => arc q.1 q.2) →
      ∀ A : FlatLift Q f.symm z, HasImmersedDisks μ
        (A.centerLift (f := C1PlusHolderDiffeo.ofContMDiffTwo f.symm) hz
          ((hL 1).inverse (T := f.toEquiv) (f.contMDiff.of_le (by decide))
            (f.symm.contMDiff.of_le (by decide)))) arc →
      P.NegativeConclusion Q μ f hL)

set_option maxHeartbeats 1400000 in
theorem theoremD_of_window
    (P : ProjectiveModel 5 3 2 proj J) (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
    (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (G : RateWindow μ f L) (hz : Transverse Q (L 1) z) :
    P.WindowConclusion Q μ f hL z := by
  refine ⟨hz,?_,?_⟩
  · intro hc arc D harc A hdisks
    exact P.theoremD_flat Q f he hv hL G.hs hc G.ha G.hu G.hsep D harc A hz
      (hdisks.contracted he (hL 2) D (fun x => (G.hsep x).le) hc)
  intro hc arc D harc A hdisks
  obtain ⟨hei,hiL,_,hci,_,_,hsep,_,_⟩ := reverse_lines f he hL G.hs hc G.ha_neg G.hu_neg G.hsep
  exact P.theoremD_flat_negative Q f he hv hL G.hs hc G.ha_neg G.hu_neg G.hsep D harc A hz
    (hdisks.contracted hei (hiL 2) D (fun x => (hsep x).le) hci)

/-- One perturbation theorem with no externally supplied inequalities
on the actual length expansion or averaged rates. -/
theorem theoremD_window
    (P : ProjectiveModel 5 3 2 proj J) (A : W →L[ℝ] W) (e : Fin 3 → W)
    (hs : ‖A (e 0)‖ < 1) (hc : ‖A (e 1)‖ = 1) (hu : 1 < ‖A (e 2)‖)
    (z : W →L[ℝ] ℝ) (hz : z (e 1) ≠ 0) :
    ∃ ε > 0, ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
      {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
      (hL : ∀ i, InvariantTangentLine 3 f (L i)),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      (∀ i x, dist (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL i) x)
        (antipodes (e i)) < ε) →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ], Ergodic f μ →
        μ ≪ (μH[(3 : ℝ)] : Measure M) → P.WindowConclusion Q μ f hL z := by
  obtain ⟨ε,hε,h⟩ := Q.exists_window_transverse A e hs hc hu z hz
  refine ⟨ε,hε,?_⟩
  intro f L hL hD hE μ hμ he hv
  obtain ⟨G,hz'⟩ := h f hL hD hE μ
  exact P.theoremD_of_window Q f he hv hL G hz'

end ProjectiveModel
end
end LedrappierYoung.Vertical
