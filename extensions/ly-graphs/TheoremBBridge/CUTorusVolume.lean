import TheoremBBridge.CUTorusLipschitz
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Lebesgue measure for the standard torus

Use the push-forward of ordinary product Lebesgue measure restricted
to the half-open unit cube. The result is a probability. It has exactly
the null sets of three-dimensional Hausdorff measure for the path metric.
The proof needs no normalization identity between Hausdorff measure
and Euclidean volume in the Euclidean norm.
-/

open Manifold Set Filter Bundle Metric MeasureTheory
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "T" => Fin 3 → AddCircle (1 : ℝ)

def cube : Set Coeff := Set.pi univ (fun _ => Ico (0:ℝ) 1)

def wrap : Coeff → Space := proj ∘ periods

theorem wrap_lipschitz : LipschitzWith ‖periods.toContinuousLinearMap‖₊ wrap := by
  simpa only [one_mul] using! proj_lipschitz.comp periods.toContinuousLinearMap.lipschitzWith

theorem cube_volume : volume cube = 1 := by
  rw [cube,volume_pi_pi]
  simp

theorem cube_cover (x : Space) : ∃ v ∈ cube, wrap v = x := by
  let v (i : Fin 3) := (AddCircle.equivIco (1:ℝ) 0 ((x : T) i)).val
  refine ⟨v,?_,?_⟩
  · intro i _
    simpa only [zero_add] using (AddCircle.equivIco (1:ℝ) 0 ((x : T) i)).property
  apply funext
  intro i
  change ((periods.symm (periods v) i : ℝ) : AddCircle (1:ℝ)) = (x : T) i
  rw [periods.symm_apply_apply]
  exact AddCircle.coe_equivIco

theorem cube_bounded : cube ⊆ Icc (0 : Coeff) 1 := by
  intro v hv
  exact ⟨fun i => (hv i (mem_univ _)).1,fun i => (hv i (mem_univ _)).2.le⟩

/-- Normalized volume in the standard period coordinates. -/
def lebesgue : Measure Space := (volume.restrict cube).map wrap

instance : IsProbabilityMeasure lebesgue := by
  constructor
  rw [lebesgue,Measure.map_apply wrap_lipschitz.continuous.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,cube_volume]

theorem hausdorff_coeff : (μH[(3:ℝ)] : Measure Coeff) = volume := by
  simpa using (hausdorffMeasure_pi_real (ι := Fin 3))

theorem lebesgue_apply {S : Set Space} (hS : MeasurableSet S) :
    lebesgue S = volume ((wrap ⁻¹' S) ∩ cube) := by
  rw [lebesgue,Measure.map_apply wrap_lipschitz.continuous.measurable hS,
    Measure.restrict_apply (hS.preimage wrap_lipschitz.continuous.measurable)]

theorem hausdorff_ac : (μH[(3:ℝ)] : Measure Space) ≪ lebesgue := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hs => ?_
  rw [lebesgue_apply hS] at hs
  have hh : S ⊆ wrap '' ((wrap ⁻¹' S) ∩ cube) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := cube_cover x
    exact ⟨v,⟨hx,hv⟩,rfl⟩
  have he := (measure_mono hh).trans (wrap_lipschitz.hausdorffMeasure_image_le
    (by norm_num : (0:ℝ) ≤ 3) _)
  rw [hausdorff_coeff,hs,mul_zero] at he
  exact nonpos_iff_eq_zero.mp he

/-- A small part of the preimage of a null set lies in the image of
that set by a Lipschitz chart followed by a fixed translation. -/
theorem local_preimage_null {S : Set Space} (hS : μH[(3:ℝ)] S = 0) (p : Coeff) :
    ∃ U ∈ 𝓝 p, volume ((wrap ⁻¹' S) ∩ U) = 0 := by
  let x := wrap p
  let e := chartAt E x
  let d := e x - periods p
  let L := fun y => periods.symm (e y - d)
  obtain ⟨r,hr,_,hl⟩ := chart_lipschitz x
  let R := S ∩ ball x r
  have hR : μH[(3:ℝ)] R = 0 := measure_mono_null inter_subset_left hS
  have hL : LipschitzOnWith ‖periods.symm.toContinuousLinearMap‖₊ L R := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    refine (periods.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul (e y - d) (e z - d)).trans ?_
    rw [dist_sub_right]
    have h := hl.dist_le_mul y hy.2 z hz.2
    rw [NNReal.coe_one,one_mul] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hn : volume (L '' R) = 0 := by
    have h := hL.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 3)
    rw [hausdorff_coeff,hR,mul_zero] at h
    exact nonpos_iff_eq_zero.mp h
  let U := {q | e (wrap q) = periods q + d ∧ wrap q ∈ ball x r}
  have hu : U ∈ 𝓝 p := by
    have he : ∀ᶠ q in 𝓝 p, e (wrap q) = periods q + d :=
      periods.continuous.continuousAt.eventually
        (branch_translation (chart_mem_atlas E x) (x := periods p) (mem_chart_source E x))
    exact he.and (wrap_lipschitz.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds x hr))
  refine ⟨U,hu,measure_mono_null ?_ hn⟩
  rintro q ⟨hq,he,hr'⟩
  refine ⟨wrap q,⟨hq,hr'⟩,?_⟩
  change periods.symm (e (wrap q) - d) = q
  rw [he,add_sub_cancel_right,periods.symm_apply_apply]

theorem lebesgue_ac : lebesgue ≪ (μH[(3:ℝ)] : Measure Space) := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hs => ?_
  rw [lebesgue_apply hS]
  choose U hu hz using local_preimage_null hs
  let C := Icc (0 : Coeff) 1
  have hc : C ⊆ ⋃ p, interior (U p) := fun p _ =>
    mem_iUnion.mpr ⟨p,mem_interior_iff_mem_nhds.mpr (hu p)⟩
  obtain ⟨t,ht⟩ := (show IsCompact C from isCompact_Icc).elim_finite_subcover
    (fun p => interior (U p)) (fun _ => isOpen_interior) hc
  have hm : volume (⋃ p ∈ (t : Set Coeff), ((wrap ⁻¹' S) ∩ U p)) = 0 :=
    (measure_biUnion_null_iff t.countable_toSet).mpr (fun i _ => hz i)
  refine measure_mono_null ?_ hm
  rintro q ⟨hq,hc'⟩
  obtain ⟨p,hp,hu'⟩ := mem_iUnion₂.mp (ht (cube_bounded hc'))
  exact mem_iUnion₂.mpr ⟨p,hp,hq,interior_subset hu'⟩

/-- The absolute continuity condition in the center graph theorem
is exactly absolute continuity with respect to product Lebesgue measure. -/
theorem ac_iff (μ : Measure Space) :
    μ ≪ (μH[(3:ℝ)] : Measure Space) ↔ μ ≪ lebesgue :=
  ⟨fun h => h.trans hausdorff_ac,fun h => h.trans lebesgue_ac⟩

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
