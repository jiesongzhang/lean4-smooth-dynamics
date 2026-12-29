import PesinBridge.GapFubini
import PesinBridge.GapTopology
import PesinBridge.TubeRatioLimit

/-!
# Intrinsic volume derivative and Fubini theorem at a positive cut

All the parameters on a typical leaf give the same geometric
description of the measurable function defined by the tube ratios.
The area identity does not require a distortion bound or a regular
conditional distribution.
-/

open Filter MeasureTheory Set Bundle Manifold Topology
open scoped ContDiff Manifold MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    {α t : ℝ}

variable [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [CompactSpace M] [ConnectedSpace M] {a : ℝ}

omit [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M] in
/-- The intrinsic derivative criterion determines the dimension. -/
theorem FastDisk.dim_eq {T : M ≃ M} {x : M} {L P : ImmersedLeaf I(k) M α}
    (hL : FastDisk I(k) T t x L) (hP : FastDisk I(k) T t x P) : L.dim = P.dim := by
  let U : E(L.dim) →ₗ[ℝ] TangentSpace I(k) x :=
    (mfderiv 𝓘(ℝ, E(L.dim)) I(k) L.param 0).toLinearMap
  let V : E(P.dim) →ₗ[ℝ] TangentSpace I(k) x :=
    (mfderiv 𝓘(ℝ, E(P.dim)) I(k) P.param 0).toLinearMap
  have hU : Function.Injective U := L.immersion 0
  have hV : Function.Injective V := P.immersion 0
  have heq : LinearMap.range U = LinearMap.range V := by
    ext v
    exact (hL.tangent v).trans (hP.tangent v).symm
  have hdim := (LinearMap.finrank_range_of_inj hU).symm.trans
    ((congrArg (fun S : Submodule ℝ (TangentSpace I(k) x) => Module.finrank ℝ S)
      heq).trans (LinearMap.finrank_range_of_inj hV))
  simpa only [finrank_euclideanSpace_fin] using hdim

/-- Construct a parameterization with the intrinsic topology, and
identify the volume derivative at **every** point of its domain. -/
theorem ae_tube_jacobian (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv t x L) :
    ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv t x L ∧
      TubeTopology f.toHomeomorph.toEquiv t L.param ∧
      ∀ u, Real.exp (tubeLogJacobian f.toHomeomorph.toEquiv t du (L.param u)) =
        plaqueTransportJacobian I(k) I(k) L.param f u := by
  obtain ⟨σ, hs, hgap⟩ := exists_gap_below_cut f μ he ht hta hg
  obtain ⟨_, _, htop⟩ := fastLeaf_gap_control_topology f μ he ht hs hta hgap
  obtain ⟨g, hgm, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hgm.continuous, hmetric⟩
  filter_upwards [htop, hbase] with x hx hbx
  obtain ⟨L, _, hL, hT⟩ := hx
  obtain ⟨P, hd, hP⟩ := hbx
  have hdim := (hL.dim_eq hP).trans hd
  refine ⟨L, hdim, hL, hT, ?_⟩
  rw [← hdim]
  exact hT.transportJacobian f L

set_option maxHeartbeats 1500000 in
/-- The dimension, Fubini property and measurable volume derivative
follow from the intrinsic spectral cut and ambient absolute continuity. -/
theorem fastFubini_of_spectrum (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M)) :
    ∃ du : ℕ, 0 < du ∧ FastFubini μ f.toHomeomorph.toEquiv t du ∧
      Measurable (tubeLogJacobian f.toHomeomorph.toEquiv t du) ∧
      (∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
        FastDisk I(k) f.toHomeomorph.toEquiv t x L ∧
        TubeTopology f.toHomeomorph.toEquiv t L.param) ∧
      ∀ᵐ x ∂μ,
        (((μH[(du : ℝ)] : Measure M).restrict (FastLeaf f.toHomeomorph.toEquiv t x)).withDensity
          (fun y => ENNReal.ofReal (Real.exp (tubeLogJacobian f.toHomeomorph.toEquiv t du y)))).map f =
          (μH[(du : ℝ)] : Measure M).restrict (FastLeaf f.toHomeomorph.toEquiv t (f x)) := by
  obtain ⟨σ, hs, hgap⟩ := exists_gap_below_cut f μ he ht hta hg
  obtain ⟨du, hd, htop⟩ := fastLeaf_gap_control_topology f μ he ht hs hta hgap
  have hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv t x L := by
    filter_upwards [htop] with x hx
    obtain ⟨L, hdim, hL, _⟩ := hx
    exact ⟨L, hdim, hL⟩
  have hcut := ae_tube_subset_fastLeaf f μ he ht hta hg
  have hm := measurable_tubeLogJacobian
    (f := f.toHomeomorph.toEquiv) f.toHomeomorph.symm.continuous hd t
  refine ⟨du, hd, fastFubini_of_gap f μ he ht hta hg hbase hcut hvol, hm, htop,
    ae_fastLeaf_area f μ hm ?_⟩
  filter_upwards [ae_tube_jacobian f μ he ht hta hg hbase] with x hx
  obtain ⟨L, hdim, hL, _, hj⟩ := hx
  exact ⟨L, hdim, hL, hj⟩

end InvariantGraphs
