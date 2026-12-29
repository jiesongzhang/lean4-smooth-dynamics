import TheoremBBridge.CUTorusHausdorff
import TheoremBBridge.ExampleLoss
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Exact volume growth for the flat torus of Theorem D

A chart at zero and the covering map are both nonexpanding on sufficiently
small balls. Thus a closed ball in the torus has exactly the Hausdorff
measure of a Euclidean closed ball of the same radius. Translation and
normalization yield a single cubic law for the Lebesgue probability at
all centers.
-/

open Manifold Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "volE" => (μH[(3:ℝ)] : Measure E)
local notation "volT" => (μH[(3:ℝ)] : Measure Space)

theorem dimH_univ : dimH (univ : Set Space) = ENNReal.ofReal 3 := by
  have h : (μH[((3:ℝ≥0):ℝ)] : Measure Space) = volT := by norm_num
  have hd := dimH_of_hausdorffMeasure_ne_zero_ne_top (d := (3:ℝ≥0))
    (s := (univ : Set Space)) (by rw [h]; exact hausdorff_total_pos.ne')
    (by rw [h]; exact measure_ne_top _ _)
  rw [hd,ENNReal.coe_nnreal_eq]
  norm_num

theorem dimH_univ_le : dimH (univ : Set Space) ≤ ENNReal.ofReal 3 :=
  dimH_univ.le

theorem hausdorff_closedBall_origin :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
      volT (closedBall 0 r) = volE (closedBall (chartAt E (0 : Space) 0) r) := by
  let e := chartAt E (0 : Space)
  have hproj : LipschitzWith 1 e.symm := proj_lipschitz
  have he : (0 : Space) ∈ e.source := mem_chart_source E _
  obtain ⟨s,hs,hsub,hLip⟩ := chart_lipschitz 0
  obtain ⟨t,ht,hback⟩ := Metric.isOpen_iff.mp e.open_target (e 0) (e.map_source he)
  have hm := lt_min hs ht
  refine ⟨min s t / 2,half_pos hm,fun r hr₀ hr => ?_⟩
  have h₁ : closedBall (0 : Space) r ⊆ ball 0 s :=
    closedBall_subset_ball ((hr.trans_lt (half_lt_self hm)).trans_le (min_le_left _ _))
  have h₂ : closedBall (e 0) r ⊆ e.target :=
    (closedBall_subset_ball ((hr.trans_lt (half_lt_self hm)).trans_le (min_le_right _ _))).trans hback
  have hi : LipschitzOnWith 1 e (closedBall 0 r) := hLip.mono h₁
  have hzero : (0 : Space) ∈ closedBall 0 r := mem_closedBall_self (by positivity)
  have hf : closedBall (0 : Space) r ⊆ e.symm '' closedBall (e 0) r := by
    intro x hx
    have h := hi.dist_le_mul x hx 0 hzero
    rw [NNReal.coe_one,one_mul] at h
    exact ⟨e x,mem_closedBall.mpr (h.trans (mem_closedBall.mp hx)),e.left_inv (hsub (h₁ hx))⟩
  have hg : closedBall (e 0) r ⊆ e '' closedBall 0 r := by
    intro v hv
    have h := hproj.dist_le_mul v (e 0)
    rw [NNReal.coe_one,one_mul,e.left_inv he] at h
    exact ⟨e.symm v,mem_closedBall.mpr (h.trans (mem_closedBall.mp hv)),e.right_inv (h₂ hv)⟩
  refine le_antisymm ((measure_mono hf).trans ?_) ((measure_mono hg).trans ?_)
  · simpa using hproj.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 3) (closedBall (e 0) r)
  · simpa using hi.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 3)

theorem hausdorff_closedBall (x : Space) (r : ℝ) :
    volT (closedBall x r) = volT (closedBall 0 r) := by
  rw [← measure_preimage_add volT x (closedBall x r)]
  congr 1
  ext y
  have h : dist (x + y) x = dist y 0 := by
    simpa using (translation_isometry x).dist_eq y 0
  simp only [mem_preimage,mem_closedBall,h]

/-- The same constant works at every center and every sufficiently small
radius in the Riemannian distance of the torus. -/
theorem lebesgue_closedBall_cubic :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ x : Space, ∀ r : ℝ, 0 < r → r ≤ ρ →
      lebesgue.real (closedBall x r) = C * r ^ (3:ℝ) := by
  have hd : Module.finrank ℝ E = 3 := by simp
  let : Measure.IsAddHaarMeasure volE := by
    have h : (Module.finrank ℝ E : ℝ) = 3 := by rw [hd]; norm_num
    rw [← h]
    infer_instance
  have hE : 0 < (volE).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volE 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hT : 0 < (volT univ).toReal :=
    ENNReal.toReal_pos hausdorff_total_pos.ne' (measure_ne_top _ _)
  obtain ⟨ρ,hρ,h⟩ := hausdorff_closedBall_origin
  refine ⟨(volT univ).toReal⁻¹ * (volE).real (ball 0 1),ρ,
    mul_pos (inv_pos.mpr hT) hE,hρ,fun x r hr hr' => ?_⟩
  have hv := (volE).addHaar_real_closedBall (chartAt E (0 : Space) 0) hr.le
  rw [hd,measureReal_def] at hv
  rw [measureReal_def,← normalized_hausdorff,smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,hausdorff_closedBall,h r hr hr',hv]
  rw [Real.rpow_ofNat]
  ring

theorem regular_lebesgue :
    ∃ L U ρ : ℝ, LedrappierYoung.Oscillation.Regular lebesgue 3 L U ρ := by
  obtain ⟨C,ρ,hC,hρ,h⟩ := lebesgue_closedBall_cubic
  exact ⟨C,C,ρ,hC,hC,hρ,fun x r hr hr' => ⟨(h x r hr hr').ge,(h x r hr hr').le⟩⟩

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
