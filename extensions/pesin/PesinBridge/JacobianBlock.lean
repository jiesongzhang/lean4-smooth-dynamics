import PesinBridge.IntrinsicArea
import PesinBridge.PointwiseBlock
import PesinBridge.TubePositive
import PesinBridge.TubeFinite
import PesinBridge.PointwiseHolder

/-!
# A positive Hölder block for the intrinsic logarithmic Jacobian

The spectral gap supplies the tube topology at a typical center and
at all its forward iterates. These parametrizations give positive
local mass on the graph of each forward observable. Together with
pointwise distortion and finite volume this yields one measurable
block with uniform constants.
-/

open Filter MeasureTheory Set Bundle Manifold Topology
open scoped ContDiff Manifold MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [CompactSpace M] [ConnectedSpace M] {α t a : ℝ}

set_option maxHeartbeats 1600000 in
/-- The intrinsic Jacobian at a positive spectral cut admits a uniform
forward Hölder estimate on a block of positive measure. -/
theorem forwardHolderBlock_of_gap (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hdu : 0 < du)
    (hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv t x L) :
    ForwardHolderBlock μ f.toHomeomorph.toEquiv t
      (tubeLogJacobian f.toHomeomorph.toEquiv t du) := by
  obtain ⟨g, hgm, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hgm.continuous, hmetric⟩
  have hgood := ae_tube_jacobian f μ he ht hta hg hbase
  have hi : Continuous f.toHomeomorph.toEquiv.symm := f.toHomeomorph.symm.continuous
  refine forwardHolderBlock_of_pointwise hi f.toHomeomorph.continuous hdu
    (measurable_tubeLogJacobian hi hdu t) f.β_pos
    ((ae_finite_tube_volume f μ he ht hdu hbase).mono fun _ hx => hx 1) ?_ ?_
  · refine ae_all_iff.mpr fun j => ?_
    filter_upwards [hgood, (he.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae hgood,
      ae_tube_subset_fastLeaf f μ he ht hta hg] with x hx hxj hcut w hw U hU R hR
    obtain ⟨L, hdL, hL, htL, _⟩ := hx
    obtain ⟨P, hdP, hP, htP, _⟩ := hxj
    exact positive_tube_graph f j L P hdL hdP hL hP htL htP (hcut 1 hw) U hU hR
  · filter_upwards [hgood] with x hx
    obtain ⟨L, hdL, hL, htL, _⟩ := hx
    rw [← hdL]
    exact fast_pointwise_holder f hL htL

end InvariantGraphs
