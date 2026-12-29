import TheoremBBridge.CUTorusFrame
import RenormalisationCLT.Manifold.RiemannianDistance

/-!
# The Euclidean Riemannian metric and the corresponding length distance

The tangent coordinate changes of the torus are identity maps. Thus
the Euclidean scalar product in these coordinates is smooth. The metric
space structure is the finite path metric for this Riemannian tensor.
-/

open Manifold Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "TorusE" => EuclideanSpace ℝ (Fin 3)
local notation "TorusI" => 𝓘(ℝ,TorusE)
local notation "TX" => (fun x : Space => TangentSpace TorusI x)

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem local_vector {x y : Space} (hy : y ∈ (chartAt TorusE x).source) :
    (trivializationAt TorusE TX x).symmL ℝ y = (tangentSpaceCastModel TorusI y).symm.toContinuousLinearMap := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hy,coord_change hy (mem_chart_source TorusE y)]
  rfl

def tensor : TorusE →L[ℝ] TorusE →L[ℝ] ℝ := innerSL ℝ

def metric : ContMDiffRiemannianMetric TorusI ∞ TorusE TX where
  inner _ := tensor
  symm x v w := real_inner_comm (tangentSpaceCastModel TorusI x w) (tangentSpaceCastModel TorusI x v)
  pos x v hv := real_inner_self_pos.mpr (show tangentSpaceCastModel TorusI x v ≠ 0 from hv)
  isVonNBounded _ := (riemannianMetricVectorSpace TorusE).isVonNBounded 0
  contMDiff := by
    intro x
    rw [contMDiffAt_section_iff]
    apply (contMDiffAt_const (c := tensor)).congr_of_eventuallyEq
    filter_upwards [(chartAt TorusE x).open_source.mem_nhds (mem_chart_source TorusE x)] with y hy
    ext v w
    simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,local_vector hy,
      Trivialization.linearMapAt_apply,TangentBundle.trivializationAt_baseSet,hy]
    rfl

instance : RiemannianBundle TX := ⟨metric.toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle TorusI ∞ TorusE TX :=
  ⟨metric.inner,metric.contMDiff,fun _ _ _ => rfl⟩

instance : IsContinuousRiemannianBundle TorusE TX :=
  ⟨metric.inner,metric.contMDiff.continuous,fun _ _ _ => rfl⟩

instance : MetricSpace Space :=
  RenormalisationCLT.Manifold.riemannianMetricSpace TorusI Space

instance : IsRiemannianManifold TorusI Space :=
  RenormalisationCLT.Manifold.isRiemannianManifold_riemannianMetricSpace (M := Space) TorusI

/-- In this metric the lifted vectors have exactly the Euclidean norm. -/
def isometry (x : Space) : TorusE ≃ₗᵢ[ℝ] TangentSpace TorusI x where
  toLinearEquiv := (tangentSpaceCastModel TorusI x).symm.toLinearEquiv
  norm_map' v := by
    rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner]
    rfl

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
