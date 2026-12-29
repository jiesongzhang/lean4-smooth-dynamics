import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianTransport
import PesinBridge.VolumeJacobian

/-!
# Change of variables on entire fast leaves

Apply the plaque area formula on the full Euclidean parameter space.
The immersion identifies the source volume, and equivariance of fast
leaves identifies the image without choosing a second parametrization.
-/

open Filter MeasureTheory Set Bundle Manifold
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
    {α t : ℝ} {ψ : M → ℝ} {x : M} {L : ImmersedLeaf I(k) M α}

/-- Transport of the Hausdorff measure of a single fast leaf by its
tangential Jacobian. The target leaf needs no regularity assumption. -/
theorem FastDisk.area [IsContinuousRiemannianBundle E(k) R(k,M)]
    (f : C1PlusHolderDiffeo I(k) M α) (hL : FastDisk I(k) f.toHomeomorph.toEquiv t x L)
    (hm : Measurable ψ)
    (hj : ∀ u, Real.exp (ψ (L.param u)) = plaqueTransportJacobian I(k) I(k) L.param f u) :
    (((μH[(L.dim : ℝ)] : Measure M).restrict (FastLeaf f.toHomeomorph.toEquiv t x)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (ψ y)))).map f =
      (μH[(L.dim : ℝ)] : Measure M).restrict (FastLeaf f.toHomeomorph.toEquiv t (f x)) := by
  have hD (u : E(L.dim)) (_ : u ∈ (univ : Set E(L.dim))) :
      Function.Injective (plaqueTangentMap I(k) L.param u) :=
    (L.immersion u).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.injective
  have hT (z : M) (_ : z ∈ L.param '' univ) :
      Function.Injective (mfderiv I(k) I(k) f z) :=
    (f.toDiffeomorph.mfderivToContinuousLinearEquiv one_ne_zero z).injective
  have harea := map_withDensity_plaqueTransportJacobian I(k) I(k)
    isOpen_univ L.holder.1.contMDiffOn L.injective.injOn hD
    f.holder.1 f.toHomeomorph.injective.injOn hT hm.exp.ennreal_ofReal
    (fun u _ => congrArg ENNReal.ofReal (hj u))
  have he : f '' FastLeaf f.toHomeomorph.toEquiv t x =
      FastLeaf f.toHomeomorph.toEquiv t (f x) := by
    rw [fastLeaf_eq, fastLeaf_eq]
    exact SmoothDynamics.FastLeaves.image_leaf f.toHomeomorph.toEquiv t x
  rw [← he, hL.leaf]
  rw [finrank_euclideanSpace_fin, Set.image_comp, image_univ] at harea
  exact harea

/-- A measurable log Jacobian agreeing with the tangential determinant
along almost every parametrized leaf satisfies the area identity required
by `VolumeJacobian`. -/
theorem ae_fastLeaf_area [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    (f : C1PlusHolderDiffeo I(k) M α) (μ : Measure M)
    (hm : Measurable ψ)
    (hg : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv t x L ∧
      ∀ u, Real.exp (ψ (L.param u)) = plaqueTransportJacobian I(k) I(k) L.param f u) :
    ∀ᵐ x ∂μ,
      (((μH[(du : ℝ)] : Measure M).restrict (FastLeaf f.toHomeomorph.toEquiv t x)).withDensity
        (fun y => ENNReal.ofReal (Real.exp (ψ y)))).map f =
        (μH[(du : ℝ)] : Measure M).restrict (FastLeaf f.toHomeomorph.toEquiv t (f x)) := by
  obtain ⟨g, hg', hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg'.continuous, hmetric⟩
  filter_upwards [hg] with x hx
  obtain ⟨L, hdim, hL, hj⟩ := hx
  rw [← hdim]
  exact hL.area f hm hj

end InvariantGraphs
