import TheoremBBridge.RealProjectiveChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smooth quotient and the local choice of a nonzero representative

Only a local choice of representative is smooth. The smoothness of the
projection is asserted exactly on the complement of the zero vector.
-/

open Filter Set Topology Manifold
open scoped LinearAlgebra.Projectivization ContDiff Manifold

namespace LedrappierYoung.RealPlane
noncomputable section

theorem smooth_line {v : V} (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,U) ∞ line v := by
  let i := index (line v)
  have hi : line v ∈ domain i := index_nonzero _
  have h := smooth_ratio i ((line_mem_domain i hv).mp hi)
  have he : coord i ∘ line =ᶠ[𝓝 v] ratio i := by
    filter_upwards [eventually_ne_nhds hv] with w hw using coord_line i hw
  refine contMDiffAt_iff.mpr ⟨continuousAt_line hv, ?_⟩
  exact (h.congr_of_eventuallyEq he).contDiffWithinAt

/-- Smooth local sections on affine patches, jointly with the identity
of the represented lines on a neighborhood. -/
theorem local_representative (z : P) :
    ∃ s : P → V, ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,V) ∞ s z ∧
      ∀ᶠ y in 𝓝 z, s y ≠ 0 ∧ line (s y) = y := by
  let i := index z
  have hi : z ∈ domain i := index_nonzero z
  have hh : ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,U) ∞ (coord i) z :=
    contMDiffAt_extChartAt (I := 𝓘(ℝ,U)) (x := z)
  refine ⟨insert i ∘ coord i, (contMDiff_iff_contDiff.mpr (smooth_insert i) _).comp z hh, ?_⟩
  filter_upwards [(open_domain i).mem_nhds hi] with y hy
  exact ⟨insert_ne _ _, insert_coord _ hy⟩

end
end LedrappierYoung.RealPlane
