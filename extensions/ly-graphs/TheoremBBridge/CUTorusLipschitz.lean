import TheoremBBridge.CUTorusMetric
import RenormalisationCLT.Manifold.ChartMetric

/-!
# Local isometry estimates for the covering

The translated charts and the Euclidean covering are nonexpanding
where the relevant short paths stay in a chart. The covering estimate
holds globally. Both statements use the path metric of the flat tensor.
-/

open Manifold Set Filter Bundle Metric
open scoped Topology Manifold ContDiff NNReal

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "TorusI" => 𝓘(ℝ,E)

open RenormalisationCLT.Manifold

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem proj_lipschitz : LipschitzWith 1 proj := by
  refine lipschitzWith_of_norm_mfderiv_le proj (smooth_proj.of_le (by decide)) 1 one_ne_zero ?_
  intro p
  refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun v => ?_
  have h : mfderiv TorusI TorusI proj p v = isometry (proj p) (NormedSpace.fromTangentSpace p v) :=
    proj_deriv p _
  rw [h,LinearIsometryEquiv.norm_map,norm_tangentSpace_vectorSpace (v := v)]
  simp

theorem chart_derivative (x y : Space) (hy : y ∈ (chartAt E x).source) :
    (NormedSpace.fromTangentSpace (chartAt E x y)).toContinuousLinearMap.comp
      (mfderiv TorusI TorusI (chartAt E x) y) =
      (isometry y).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hm := ((contMDiffOn_chart (I := TorusI) (n := ∞) (x := x)).contMDiffAt
    ((chartAt E x).open_source.mem_nhds hy)).mdifferentiableAt (by decide)
  have h : proj (chartAt E y y) ∈ (chartAt E x).source := by rw [chart_inverse]; exact hy
  rw [mfderiv,ite_eq_left hm]
  apply ContinuousLinearMap.ext
  intro v
  change fderivWithin ℝ (chartAt E x ∘ proj) (range id) (chartAt E y y) v = v
  rw [range_id,fderivWithin_univ,branch_deriv (chart_mem_atlas E x) h]
  rfl

theorem chart_lipschitz (x : Space) :
    ∃ r > (0:ℝ), ball x r ⊆ (chartAt E x).source ∧
      LipschitzOnWith 1 (chartAt E x) (ball x r) := by
  obtain ⟨δ,hδ,he⟩ := Metric.isOpen_iff.mp (chartAt E x).open_source x (mem_chart_source E x)
  refine ⟨δ/3,by positivity,(ball_subset_ball (by linarith : δ/3 ≤ δ)).trans he,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [NNReal.coe_one,one_mul]
  rw [mem_ball] at hy hz
  have hd : dist y z < 2 * (δ/3) := by
    linarith only [hy,hz,dist_triangle_right y z x]
  have hb : ball z (2*(δ/3)) ⊆ (chartAt E x).source := by
    intro t ht
    apply he
    rw [mem_ball] at ht ⊢
    linarith only [dist_triangle t z x,ht,hz]
  have hc : ContMDiffOn TorusI TorusI 1 (chartAt E x) (ball z (2*(δ/3))) :=
    contMDiffOn_chart.mono hb
  rw [← one_mul (dist y z)]
  refine dist_coord_le_of_norm_mfderiv_ball zero_lt_one hd hc ?_
  intro t ht
  rw [chart_derivative x t (hb ht)]
  exact (isometry t).symm.toLinearIsometry.norm_toContinuousLinearMap_le

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
