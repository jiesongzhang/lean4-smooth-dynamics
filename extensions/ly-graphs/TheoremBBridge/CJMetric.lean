import TheoremBBridge.CJMetricLocal

/-!
# A smooth Riemannian metric from a finite-dimensional smooth atlas

The local Euclidean forms belong to an open chart about each point.
A smooth partition of unity glues them inside the convex set of
positive definite forms whose unit ellipsoids are bounded for the
pre-existing topology on the tangent fibers.
-/

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace LedrappierYoung

noncomputable section

namespace SmoothMetric

variable (E M : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
local notation "T" => (fun x : M => TangentSpace I x)
local notation "B" => (fun x : M => Form (TangentSpace I x))

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1700000 in
/-- A smooth positive scalar product on the tangent bundle. -/
def onTangent : ContMDiffRiemannianMetric I ∞ E T := by
  let t (x : M) := {g : B x | Good g}
  have h := exists_contMDiffSection_forall_mem_convex_of_local I
    (F_fiber := Form E) (n := ⊤) B t (fun _ => Good.convex) (local_form (E := E))
  let s := Classical.choose h
  have hs (x : M) : Good (s x) := Classical.choose_spec h x
  exact ⟨s,fun x => (hs x).symm,fun x => (hs x).pos,fun x => (hs x).bounded,s.contMDiff⟩

end SmoothMetric

namespace RealPlane

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ,E(d))

/-- The five-dimensional instance used for the projective tangent bundle. -/
def smooth_metric (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E(5) M] [IsManifold I(5) ∞ M] :
    ContMDiffRiemannianMetric I(5) ∞ E(5) (fun x : M => TangentSpace I(5) x) :=
  SmoothMetric.onTangent E(5) M

end RealPlane
end
end LedrappierYoung
