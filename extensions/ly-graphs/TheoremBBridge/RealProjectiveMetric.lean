import TheoremBBridge.CJMetric
import TheoremBBridge.RealProjectiveMap
import RenormalisationCLT.Manifold.RiemannianDistance

/-!
# A smooth length metric on the space of tangent lines

We make one fixed choice before introducing any dynamics or measure.
The metric topology is definitionally the product topology.
-/

open Manifold Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace LedrappierYoung.RealPlane

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun x : N => TangentSpace I(d) x)

variable (M : Type) [TopologicalSpace M] [ChartedSpace E(3) M]
    [IsManifold I(3) ∞ M] [T2Space M] [CompactSpace M]

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

scoped instance : RiemannianBundle TX(5, Total M) :=
  ⟨(smooth_metric (Total M)).toRiemannianMetric⟩

scoped instance : IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5, Total M) :=
  ⟨(smooth_metric (Total M)).inner, (smooth_metric (Total M)).contMDiff, fun _ _ _ => rfl⟩

scoped instance : IsContinuousRiemannianBundle E(5) TX(5, Total M) :=
  ⟨(smooth_metric (Total M)).inner, (smooth_metric (Total M)).contMDiff.continuous,
    fun _ _ _ => rfl⟩

variable [ConnectedSpace M]

scoped instance : MetricSpace (Total M) :=
  RenormalisationCLT.Manifold.riemannianMetricSpace I(5) (Total M)

scoped instance : IsRiemannianManifold I(5) (Total M) :=
  RenormalisationCLT.Manifold.isRiemannianManifold_riemannianMetricSpace (M := Total M) I(5)

scoped instance : MeasurableSpace (Total M) := borel (Total M)

scoped instance : BorelSpace (Total M) := ⟨rfl⟩

end
end LedrappierYoung.RealPlane
