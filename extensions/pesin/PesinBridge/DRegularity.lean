import PesinBridge.DBase
import PesinBridge.DVerticalGrowth
import PesinBridge.CPointwise

/-!
# Hausdorff rigidity at C¹ regularity upstairs

The map on the total space can be merely C¹. If the lower Hausdorff
dimension of the graph measure does not exceed the base dimension,
then the graph is pointwise Lipschitz on typical intrinsic fast balls.
In particular a positive-measure failure implies strict dimension gain.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory ENNReal NNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin SmoothDynamics.GraphDimension

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [CompactSpace M] [ConnectedSpace M] {α t a b : ℝ}
    [MetricSpace N] [ChartedSpace E(d) N] [IsManifold I(d) ∞ N] [RiemannianBundle R(d,N)]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
    {proj : N → M} {φ : M → N}

set_option maxHeartbeats 1600000 in
theorem no_gain_leaf_Lipschitz_C1 (f : C1PlusHolderDiffeo I(k) M α) (F : N ≃ N)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M))
    (hF : ContMDiff I(d) I(d) 1 F) (hFi : ContMDiff I(d) I(d) 1 F.symm)
    (hp : ContMDiff I(d) I(k) 1 proj) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hbt : b < t) (hvert : ∀ᵐ x ∂μ, VerticalGrowth d k F proj (φ x) b)
    (hno : lowerHD (μ.map φ) ≤ ENNReal.ofReal (k : ℝ)) :
    ∀ᵐ x ∂μ, ∃ L > (0:ℝ), ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ y ∈ leafBall f.toHomeomorph.toEquiv t ρ x, dist (φ x) (φ y) ≤ L*ρ := by
  obtain ⟨g,hm',hmet⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g,hm'.continuous,hmet⟩
  obtain ⟨G,hG,hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G,hG.continuous,hmet'⟩
  obtain ⟨_,hlip⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff proj hp
  exact ae_leaf_lipschitz_of_no_gain f μ he ht hta hg hvol hm hφ hlip hid hbt
    (fun _ _ hu he' => verticalWindowBound_of_C1_growth f.toHomeomorph.toEquiv F μ he
      f.holder_symm.1 hF hFi hp hm hφ hid hvert hu he') hno

theorem strict_gain_of_rough_C1 (f : C1PlusHolderDiffeo I(k) M α) (F : N ≃ N)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M))
    (hF : ContMDiff I(d) I(d) 1 F) (hFi : ContMDiff I(d) I(d) 1 F.symm)
    (hp : ContMDiff I(d) I(k) 1 proj) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hbt : b < t) (hvert : ∀ᵐ x ∂μ, VerticalGrowth d k F proj (φ x) b)
    {q : ℝ} (hq : q < 1)
    (hrough : ∃ᵐ x ∂μ, ¬ LeafPowerAbove f.toHomeomorph.toEquiv t φ x q) :
    ENNReal.ofReal (k : ℝ) < lowerHD (μ.map φ) := by
  by_contra! hno
  apply hrough
  filter_upwards [no_gain_leaf_Lipschitz_C1 f F μ he ht hta hg hvol hF hFi hp hm hφ hid
    hbt hvert hno] with x hx
  obtain ⟨L,_,hl⟩ := hx
  apply not_not.mpr
  refine ⟨1,L,hq,?_⟩
  filter_upwards [hl,self_mem_nhdsWithin] with r hr hr'
  rw [Real.rpow_one]
  exact leafOscillation_le hr' hr

end InvariantGraphs
