import TheoremBBridge.RealProjectiveTotal

/-!
# Smooth identification of the five-dimensional atlas with the product
-/

open Filter Set Topology Manifold
open scoped ContDiff Manifold

namespace LedrappierYoung.RealPlane
noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "J" => (ModelWithCorners.prod I(3) 𝓘(ℝ,U))

variable {M : Type} [TopologicalSpace M] [ChartedSpace E(3) M]

set_option maxHeartbeats 1000000 in
theorem smooth_pack : ContMDiff J I(5) ∞ (pack (M := M)) := by
  intro x
  refine contMDiffAt_iff_target.mpr ⟨pack.continuous.continuousAt, ?_⟩
  exact (contMDiff_iff_contDiff.mpr combine.contDiff _).comp x
    (contMDiffAt_extChartAt (I := J) (x := x))

set_option maxHeartbeats 1000000 in
theorem smooth_unpack : ContMDiff I(5) J ∞ (pack (M := M)).symm := by
  intro x
  refine contMDiffAt_iff_target.mpr ⟨pack.symm.continuous.continuousAt, ?_⟩
  have h : ContMDiffAt I(5) 𝓘(ℝ,E(3) × U) ∞
      (combine.symm ∘ extChartAt I(5) x) x :=
    (contMDiff_iff_contDiff.mpr combine.symm.contDiff _).comp x
      (contMDiffAt_extChartAt (I := I(5)) (x := x))
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun y => (combine.symm_apply_apply
    (extChartAt J (pack.symm x) (pack.symm y))).symm

end
end LedrappierYoung.RealPlane
