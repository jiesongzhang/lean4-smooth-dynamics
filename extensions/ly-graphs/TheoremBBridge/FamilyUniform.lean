import TheoremBBridge.FamilyConcentration
import TheoremBBridge.ApproxDensity

/-!
# Uniform density of violations of supercritical Hölder bounds

Concentration for one observable also controls every map which
dominates its distances up to a constant. The exceptional proportion
tends to zero uniformly, including when the center varies with scale.
-/

open Set Metric MeasureTheory Filter Real
open scoped Topology ENNReal

namespace LedrappierYoung.Oscillation
noncomputable section

variable {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X]
  [MetricSpace Y] [MetricSpace Z] {μ : Measure X} [IsFiniteMeasure μ]
  {g : X → Y} {f : X → Z} {D L U ρ β A : ℝ}

theorem uniform_density_of_concentration (hvol : Regular μ D L U ρ) (hβ : 0 < β)
    (hc : ∀ M : ℝ, 0 < M → ∃ d B ε : ℝ, D < d ∧ 0 < B ∧ 0 < ε ∧
      ∀ x : X, ∀ z : Y, ∀ r : ℝ, 0 < r → r < ε →
        μ.real (closedBall x r ∩ g ⁻¹' closedBall z (M * r ^ β)) ≤ B * r ^ d)
    (hA : 0 < A) (hf : ∀ x y, dist (g x) (g y) ≤ A * dist (f x) (f y)) (C : ℝ) :
    TendstoUniformly (fun r x => badHolderDensity μ f x β C r) (fun _ => 1) (𝓝[>] 0) := by
  let M := max 1 C
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨d,B,ε,hd,hB,hε,h⟩ := hc _ (mul_pos hA hM)
  have hL := hvol.lower
  have hp := sub_pos.mpr hd
  have ht : Tendsto (fun r : ℝ => B / L * r ^ (d - D)) (𝓝[>] 0) (𝓝 0) := by
    have hh := (Real.continuousAt_rpow_const (0:ℝ) (d-D) (.inr hp.le)).continuousWithinAt
      (s := Ioi (0:ℝ))
    simpa [Real.zero_rpow hp.ne'] using hh.tendsto.const_mul (B/L)
  refine Metric.tendstoUniformly_iff.mpr fun η hη => ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε hvol.radius),
    ht.eventually (gt_mem_nhds hη)] with r hr hu x
  obtain ⟨hr₀,hr'⟩ := hr
  obtain ⟨hrε,hrρ⟩ := lt_min_iff.mp hr'
  have hl := (hvol.bounds x r hr₀ hrρ.le).1
  have hpos := (mul_pos hL (rpow_pos_of_pos hr₀ D)).trans_le hl
  have hle : badHolderDensity μ f x β C r ≤ 1 :=
    (div_le_one hpos).mpr (measureReal_mono inter_subset_left)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle)]
  refine lt_of_le_of_lt ?_ hu
  rw [sub_le_comm,badHolderDensity,le_div_iff₀ hpos,sub_mul,one_mul,sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl ((h x (g x) r hr₀ hrε).trans ?_))
  · refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro y hy
    by_cases hxy : C * dist x y ^ β < dist (f x) (f y)
    · exact Or.inl ⟨hy,hxy⟩
    refine Or.inr ⟨hy,?_⟩
    rw [mem_preimage,mem_closedBall,dist_comm,mul_assoc]
    have hdist : dist x y ≤ r := by rw [dist_comm]; exact hy
    exact (hf x y).trans (mul_le_mul_of_nonneg_left ((not_lt.mp hxy).trans
      (mul_le_mul (le_max_right 1 C) (rpow_le_rpow dist_nonneg hdist hβ.le)
        (rpow_nonneg dist_nonneg _) hM.le)) hA.le)
  · rw [Real.rpow_sub hr₀,div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)

end
end LedrappierYoung.Oscillation
