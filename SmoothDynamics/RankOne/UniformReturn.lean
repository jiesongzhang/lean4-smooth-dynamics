/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformFixedSection
public import SmoothDynamics.RankOne.OrbitChart
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Positivity

/-!
# Fixed sections for a family of vertical returns

The orbit differential identifies the vertical derivative of every return
with the same model map. Uniform freeness controls the inverse change of
coordinates. Thus the model's lack of fixed vectors gives a quantitative
lower bound on the vertical displacement in all the plaques.
-/

@[expose] public section

open Metric
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι Y V : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform data in submersion coordinates. The covariance used for
linearization is pointwise. We need uniform bounds for the maps and
a uniform lower bound only for the orbit differentials. -/
structure UniformReturn (T : ι → Y × V → V) (S : ι → V × (Y × V) → V)
    (B : V →L[ℝ] V) : Prop where
  pointwise : ∀ i, VerticalReturn (T i) (S i) B
  smooth : UniformlySmooth T
  move : UniformlySmooth S
  lower : ∃ K : ℝ, 0 < K ∧ ∀ i v, ‖v‖ ≤ K * ‖fderiv ℝ (fiberOrbit (S i)) 0 v‖

/-- Move a point of the fixed section by the marked vertical parameter. -/
def sectionChart (S : V × (Y × V) → V) (s : Y → V) (z : Y × V) : Y × V :=
  (z.1, S (z.2, z.1, s z.1))

namespace UniformReturn

variable {T : ι → Y × V → V} {S : ι → V × (Y × V) → V} {B : V →L[ℝ] V}
  (A : UniformReturn T S B)

private theorem model_lower [FiniteDimensional ℝ V] (hn : ∀ v, B v = v → v = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ v, ‖v‖ ≤ K * ‖v - B v‖ := by
  let L := ContinuousLinearMap.id ℝ V - B
  have h : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact hn v (sub_eq_zero.mp (show v - B v = 0 from hv)).symm
  obtain ⟨K, hK, hL⟩ := L.toLinearMap.injective_iff_antilipschitz.mp h
  exact ⟨K, NNReal.coe_pos.mpr hK, L.bound_of_antilipschitz hL⟩

include A

theorem orbit : UniformlySmooth (fun i ↦ fiberOrbit (S i)) :=
  A.move.comp (UniformlySmooth.linear (ContinuousLinearMap.inl ℝ V (Y × V)))
    (fun _ ↦ rfl)

/-- The transversality estimate for the fixed point equation is a consequence
of conjugacy of the vertical derivative. -/
theorem displacement [FiniteDimensional ℝ V] :
    ∃ C : ℝ, 0 < C ∧ ∀ i v, ‖v‖ ≤ C * ‖v - fderiv ℝ (T i) 0 (0, v)‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, zero_lt_one, fun i ↦ isEmptyElim i⟩
  obtain ⟨i₀⟩ := hι
  obtain ⟨J, hJ, hj⟩ := model_lower (A.pointwise i₀).nondegenerate
  obtain ⟨K, hK, hk⟩ := A.lower
  obtain ⟨M, hM, hm⟩ := A.orbit.fderiv_zero
  refine ⟨M * (J * K), by positivity, fun i v ↦ ?_⟩
  let L := fderiv ℝ (fiberOrbit (S i)) 0
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp (A.pointwise i).free
  obtain ⟨w, rfl⟩ := hs v
  have hconj : fderiv ℝ (T i) 0 (0, L w) = L (B w) := (A.pointwise i).linearization w
  rw [hconj, ← map_sub, mul_assoc, mul_assoc]
  exact (L.le_of_opNorm_le (hm i) w).trans
    (mul_le_mul_of_nonneg_left
      ((hj w).trans (mul_le_mul_of_nonneg_left (hk i (w - B w)) hJ.le)) hM.le)

variable {s : ι → Y → V}

private theorem section_action (hs : UniformFixedSection T s) :
    UniformlySmooth (fun i (z : Y × V) ↦ S i (z.2, z.1, s i z.1)) :=
  A.move.comp hs.orbit_input (fun i ↦ by simp [hs.zero])

theorem chart_smooth (hs : UniformFixedSection T s) :
    UniformlySmooth (fun i ↦ sectionChart (S i) (s i)) :=
  (UniformlySmooth.linear (ContinuousLinearMap.fst ℝ Y V)).prodMk (A.section_action hs)

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]

/-- Returns through the chosen centers have a uniformly smooth fixed section. -/
theorem section_exists : ∃ s, UniformFixedSection T s := by
  obtain ⟨_, hC, h⟩ := A.displacement
  exact A.smooth.fixed_section (fun i ↦ (A.pointwise i).fixed) hC h

/-- Both directions of the coordinates obtained by moving the fixed section
are uniformly smooth. The orbit derivative alone controls their vertical
invertibility at the origin. -/
theorem chart :
    ∃ s e, UniformFixedSection T s ∧
      UniformLocalInverse (fun i ↦ sectionChart (S i) (s i)) e := by
  obtain ⟨s, hs⟩ := A.section_exists
  let F := fun i (z : Y × V) ↦ S i (z.2, z.1, s i z.1)
  have h₀ (i) : F i 0 = 0 := by
    simpa only [F, Prod.fst_zero, Prod.snd_zero, hs.zero, Prod.mk_zero_zero] using
      (A.pointwise i).zero
  have hf : UniformlySmooth F := A.section_action hs
  obtain ⟨K, hK, hb⟩ := A.lower
  have hl (i v) : ‖v‖ ≤ K * ‖fderiv ℝ (F i) 0 (0, v)‖ := by
    have he : F i ∘ (fun w : V ↦ ((0 : Y), w)) = fiberOrbit (S i) := by
      funext w
      simp only [F, fiberOrbit, Function.comp_apply, hs.zero, Prod.mk_zero_zero]
    have hd := ((hf.at_zero i).differentiableAt (by simp)).hasFDerivAt.comp (0 : V)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Y) (0 : V))
    rw [he] at hd
    have h := hb i v
    rw [hd.fderiv] at h
    exact h
  obtain ⟨e, he⟩ := hf.inverse_over_base h₀ hK hl
  exact ⟨s, e, hs, he⟩

end UniformReturn

end SmoothDynamics.RankOne
