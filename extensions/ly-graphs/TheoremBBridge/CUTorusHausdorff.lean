import TheoremBBridge.CUTorusHaar

/-!
# Normalization of flat Hausdorff volume

Translations are isometries of the Riemannian distance because their
differentials in the global orthonormal frame are identities. Hence the
Hausdorff volume is itself translation invariant and, after division
by its total mass, agrees with the standard Lebesgue probability.
-/

open Manifold Set Filter Bundle Metric MeasureTheory
open RenormalisationCLT.Manifold
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "TorusI" => 𝓘(ℝ,E)
local notation "vol₃" => (μH[(3:ℝ)] : Measure Space)

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem translation_smooth (c : Space) :
    ContMDiff TorusI TorusI ∞ (fun x => c + x) := by
  have h : ContMDiff TorusI TorusI ∞ (fun x => x - (-c)) :=
    smooth_sub.comp (contMDiff_id.prodMk contMDiff_const)
  simpa only [sub_neg_eq_add,add_comm] using h

theorem translation_deriv (c x : Space) (w : E) :
    mfderiv TorusI TorusI (fun x => c + x) x (isometry x w) = isometry (c+x) w := by
  obtain ⟨u,rfl⟩ := surjective_proj c
  rw [mfderiv,ite_eq_left ((translation_smooth (proj u)).mdifferentiable (by decide) x)]
  let e := chartAt E (proj u + x)
  let p := chartAt E x x
  have he : proj (u + p) ∈ e.source := by
    rw [map_add,chart_inverse]
    exact mem_chart_source E _
  have ha : HasFDerivAt (fun v => u + v) (ContinuousLinearMap.id ℝ E) p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).const_add u
  have hd := (branch_smooth (chart_mem_atlas E _) he).differentiableAt (by decide)
  have hf : e ∘ (fun x => proj u + x) ∘ proj = (e ∘ proj) ∘ (fun v => u + v) := by
    funext v
    simp only [Function.comp_apply,map_add]
  change fderivWithin ℝ (e ∘ (fun x => proj u + x) ∘ proj) (range id) p w = w
  rw [range_id,fderivWithin_univ,hf,fderiv_comp _ hd ha.differentiableAt,
    branch_deriv (chart_mem_atlas E _) he,ha.fderiv]
  rfl

theorem translation_lipschitz (c : Space) : LipschitzWith 1 (fun x => c + x) := by
  refine lipschitzWith_of_norm_mfderiv_le _ ((translation_smooth c).of_le (by decide))
    1 one_ne_zero ?_
  intro x
  refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun v => ?_
  obtain ⟨w,rfl⟩ := (isometry x).surjective v
  rw [translation_deriv,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  simp

theorem translation_isometry (c : Space) : Isometry (fun x => c + x) := by
  have h (a x y : Space) : dist (a + x) (a + y) ≤ dist x y := by
    simpa only [NNReal.coe_one,one_mul] using (translation_lipschitz a).dist_le_mul x y
  refine Isometry.of_dist_eq fun x y => le_antisymm (h c x y) ?_
  simpa only [neg_add_cancel_left] using h (-c) (c + x) (c + y)

instance : Measure.IsAddLeftInvariant vol₃ where
  map_add_left_eq_self c := by
    have hs : Function.Surjective (fun x => c + x) :=
      fun x => ⟨x - c,add_sub_cancel _ _⟩
    rw [(translation_isometry c).map_hausdorffMeasure (Or.inr hs),hs.range_eq,
      Measure.restrict_univ]

instance : IsFiniteMeasure vol₃ where
  measure_univ_lt_top := by
    have hc : (univ : Set Space) ⊆ wrap '' cube := fun x _ => cube_cover x
    have h := (measure_mono hc).trans (wrap_lipschitz.hausdorffMeasure_image_le
      (by norm_num : (0:ℝ) ≤ 3) _)
    rw [hausdorff_coeff,cube_volume,mul_one] at h
    exact h.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by finiteness))

theorem hausdorff_total_pos : 0 < vol₃ univ := by
  apply pos_of_ne_zero
  intro he
  have h := lebesgue_ac he
  rw [measure_univ] at h
  exact one_ne_zero h

theorem hausdorff_eq : vol₃ = (vol₃ univ) • lebesgue := by
  have he := Measure.isAddLeftInvariant_eq_smul vol₃ lebesgue
  have ht := congrArg (fun μ : Measure Space => μ univ) he
  rw [smul_apply,measure_univ (μ := lebesgue),ENNReal.smul_def,smul_eq_mul,mul_one] at ht
  rw [ht]
  exact he

theorem normalized_hausdorff : (vol₃ univ)⁻¹ • vol₃ = lebesgue := by
  calc
    _ = (vol₃ univ)⁻¹ • ((vol₃ univ) • lebesgue) := by
      exact congrArg (fun μ : Measure Space => (vol₃ univ)⁻¹ • μ) hausdorff_eq
    _ = lebesgue := by
      rw [smul_smul,ENNReal.inv_mul_cancel hausdorff_total_pos.ne' (measure_ne_top _ _),one_smul]

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
