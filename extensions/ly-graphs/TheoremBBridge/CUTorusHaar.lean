import TheoremBBridge.CUTorusVolume
import TheoremBBridge.CUTorusDescent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar probability and the product automorphism

Lebesgue measure defined using the half-open unit cube coincides with
the product of the three standard circle measures. The integral block
acts by an additive automorphism, so it preserves this probability.
-/

open Manifold Set Filter Bundle Metric MeasureTheory
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "C₁" => AddCircle (1 : ℝ)
local notation "T" => Fin 3 → C₁

set_option maxHeartbeats 1100000

/-- The identification with three ordinary circles preserves the topology. -/
def ofCircles : T →+ Space where
  toFun x := x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ofCircles_continuous : Continuous ofCircles := continuous_id

theorem circle_measure : MeasurePreserving ((↑) : ℝ → C₁)
    (volume.restrict (Ico (0:ℝ) 1)) volume := by
  rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc' (by simp) (by simp))]
  simpa only [zero_add] using AddCircle.measurePreserving_mk (1:ℝ) 0

theorem three_circles :
    MeasurePreserving (fun v : Coeff => fun i : Fin 3 => (v i : C₁))
      (volume.restrict cube) volume := by
  rw [cube,volume_pi,Measure.restrict_pi_pi]
  exact measurePreserving_pi (fun _ : Fin 3 => volume.restrict (Ico (0:ℝ) 1))
    (fun _ : Fin 3 => (volume : Measure C₁)) (f := fun _ : Fin 3 => ((↑) : ℝ → C₁))
      (fun _ => circle_measure)

theorem lebesgue_eq_product : lebesgue = (volume : Measure T).map ofCircles := by
  have he : wrap = ofCircles ∘ (fun v : Coeff => fun i : Fin 3 => (v i : C₁)) := by
    funext v
    apply funext
    intro i
    change ((periods.symm (periods v) i : ℝ) : C₁) = (v i : C₁)
    rw [periods.symm_apply_apply]
  rw [lebesgue,he,← Measure.map_map ofCircles_continuous.measurable three_circles.measurable,
    three_circles.map_eq]

instance : Measure.IsAddHaarMeasure lebesgue := by
  rw [lebesgue_eq_product]
  exact Measure.isAddHaarMeasure_map_of_isFiniteMeasure volume ofCircles ofCircles_continuous
    (fun x => ⟨x,rfl⟩)

def productHom (A : HyperbolicBlock) : Space →+ Space where
  toFun := product A
  map_zero' := by
    simpa only [map_zero] using product_proj A 0
  map_add' := by
    intro x y
    obtain ⟨u,rfl⟩ := surjective_proj x
    obtain ⟨v,rfl⟩ := surjective_proj y
    rw [← map_add,product_proj,product_proj,product_proj,map_add,map_add]

theorem product_preserves (A : HyperbolicBlock) :
    MeasurePreserving (product A) lebesgue lebesgue :=
  AddMonoidHom.measurePreserving (f := productHom A) (product_smooth A).continuous
    (product A).surjective rfl

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
