import TheoremBBridge.VerticalFlat

/-!
# Center geometry on a Euclidean cover

The lift of the base dynamics, a transverse height, and a family of
contracting immersed disks provide the geometric input used at both
regularities. The angle observation is exactly the unoriented one of
the strong-arc construction.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}

namespace FlatLift

variable [FiniteDimensional ℝ V] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    {μ : Measure M} [IsProbabilityMeasure μ] {arc : M → ℝ → M}
    {U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (A : FlatLift Q f z)

set_option maxHeartbeats 1600000 in
theorem local_patches (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U)
    (hz : Transverse Q C z) (h : HasPlanarDisks μ (A.centerLift hz hC) arc) :
    HasLocalPatches μ f.toHomeomorph.toEquiv arc (Q.observation hC)
      (lineExpansion 3 f C) (lineExponent 3 μ f C) V := by
  rw [← A.observation hz hC]
  exact planar_patches f he hv hU hC hc ha h

set_option maxHeartbeats 1600000 in
theorem supported (he : Ergodic f μ) (hv : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hc : 0 < lineExponent 3 μ f C) (ha : 2 * lineExponent 3 μ f C < lineExponent 3 μ f U)
    (hz : Transverse Q C z) (h : HasPlanarDisks μ (A.centerLift hz hC) arc) :
    ∃ G : Set M, MeasurableSet G ∧
      Nonempty (BackwardBlock f.toHomeomorph.toEquiv (lineExpansion 3 f C) G) ∧
      Nonempty (CenterArc.Patch μ f.toHomeomorph.toEquiv arc (Q.observation hC) G V) :=
  supported_patch f he hv hU hC hc ha (A.local_patches he hv hU hC hc ha hz h)

end FlatLift

end
end LedrappierYoung.Vertical
