import TheoremBBridge.RealProjectiveMetric
import TheoremBBridge.VerticalModel

/-!
# The projective model of a three-manifold in smooth tangent coordinates
-/

open Manifold Bundle
open scoped ContDiff Topology Manifold

namespace LedrappierYoung.RealPlane
noncomputable section

open LedrappierYoung.Vertical

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M]
    [IsManifold I(3) ∞ M] [CompactSpace M] [ConnectedSpace M]

set_option maxHeartbeats 1500000 in
theorem model (hframe : ContMDiff ((I(3)).prod I(3)) (I(3)).tangent ∞
    (fun p : M × E(3) =>
      (⟨p.1,(tangentSpaceCastModel I(3) p.1).symm p.2⟩ : TangentBundle I(3) M)))
    (hinv : ContMDiff (I(3)).tangent I(3) ∞
      (fun p : TangentBundle I(3) M => tangentSpaceCastModel I(3) p.1 p.2)) :
    ProjectiveModel 5 3 2 (base (M := M)) direction where
  regularity := by decide
  over _ _ _ := rfl
  same_line x _ _ hv hw := direction_eq x hv hw
  smooth p hp := (smooth_project hinv p hp).of_le (by decide)
  sections z := by
    obtain ⟨s,hs,he⟩ := smooth_section hframe z
    exact ⟨s,hs.of_le (by decide),he⟩

end
end LedrappierYoung.RealPlane
