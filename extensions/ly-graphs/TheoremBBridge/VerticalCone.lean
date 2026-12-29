import TheoremBBridge.VerticalPatch
import TheoremBBridge.SlopeDirection

/-!
# Slopes in a fixed linear projection of the covering space

A nonvertical unit generator has a slope given by a quotient of
two linear functionals. Uniform transversality gives its Lipschitz
bound in the unoriented chord metric, including for opposite signs.
-/

open Filter MeasureTheory Set InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc TopologicalSpace
open scoped Topology ContDiff

namespace LedrappierYoung.Vertical

noncomputable section

/-- Data common to all local center-unstable charts in the covering space. -/
structure CenterLift {X : Type} [MeasurableSpace X] (f : X ≃ X) (v : X → ℝ)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  F : V → V
  proj : V → X
  e : X → V
  d : X → ℝ
  inv : InvariantLine F proj f e d
  meas : Measurable d
  expansion : ∀ x, |d x| = v x
  z : V →L[ℝ] ℝ
  D : ℝ
  displacement : ∀ q, |z (F q) - z q| ≤ D
  K : ℝ
  nonneg : 0 ≤ K
  cone : ∀ x, 1 ≤ K * |z (e x)|

namespace CenterLift

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [MeasurableSpace X] {f : X ≃ X} {v : X → ℝ}
    (P : CenterLift f v V)

def observation (x : X) : NonemptyCompacts V := antipodes (P.e x)

def slope (u : V →L[ℝ] ℝ) (x : X) : ℝ := u (P.e x) / P.z (P.e x)

theorem transverse (x : X) : P.z (P.e x) ≠ 0 := by
  intro he
  have h := P.cone x
  rw [he, abs_zero, mul_zero] at h
  exact zero_lt_one.not_ge h

private theorem slope_mul (u : V →L[ℝ] ℝ) (x : X) :
    P.slope u x * P.z (P.e x) = u (P.e x) :=
  div_mul_cancel₀ _ (P.transverse x)

private theorem slope_bound (u : V →L[ℝ] ℝ) (x : X) :
    |P.slope u x| ≤ P.K * ‖u‖ := by
  have hb := u.le_opNorm (P.e x)
  rw [P.inv.unit, mul_one, Real.norm_eq_abs] at hb
  calc
    _ ≤ |P.slope u x| * (P.K * |P.z (P.e x)|) :=
      le_mul_of_one_le_right (abs_nonneg _) (P.cone x)
    _ = P.K * |u (P.e x)| := by rw [mul_left_comm, ← abs_mul, P.slope_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb P.nonneg

def slopeConstant (u : V →L[ℝ] ℝ) : ℝ := P.K * (‖u‖ + P.K * ‖u‖ * ‖P.z‖)

theorem slopeConstant_nonneg (u : V →L[ℝ] ℝ) : 0 ≤ P.slopeConstant u := by
  have hk := P.nonneg
  unfold slopeConstant
  positivity

private theorem compare (u : V →L[ℝ] ℝ) (x y : X) (w : V)
    (h : (P.slope u y - P.slope u x) * P.z (P.e x) =
      u w - P.slope u y * P.z w) :
    dist (P.slope u x) (P.slope u y) ≤ P.slopeConstant u * ‖w‖ := by
  have hu := u.le_opNorm w
  have hz := P.z.le_opNorm w
  rw [Real.norm_eq_abs] at hu hz
  rw [dist_comm, Real.dist_eq]
  calc
    _ ≤ |P.slope u y - P.slope u x| * (P.K * |P.z (P.e x)|) :=
      le_mul_of_one_le_right (abs_nonneg _) (P.cone x)
    _ = P.K * |u w - P.slope u y * P.z w| := by rw [mul_left_comm, ← abs_mul, h]
    _ ≤ P.K * (‖u‖ * ‖w‖ + P.K * ‖u‖ * (‖P.z‖ * ‖w‖)) := by
      apply mul_le_mul_of_nonneg_left _ P.nonneg
      refine (abs_sub _ _).trans (add_le_add hu ?_)
      rw [abs_mul]
      exact mul_le_mul (P.slope_bound u y) hz (abs_nonneg _) (mul_nonneg P.nonneg (norm_nonneg _))
    _ = _ := by unfold slopeConstant; ring

/-- A line gives the same test slope for both signs of its generator. -/
theorem slope_dist (u : V →L[ℝ] ℝ) (x y : X) :
    dist (P.slope u x) (P.slope u y) ≤
      P.slopeConstant u * dist (P.observation x) (P.observation y) := by
  rw [observation, observation, dist_antipodes, chord,
    mul_min_of_nonneg _ _ (P.slopeConstant_nonneg u)]
  apply le_min
  · apply P.compare
    rw [map_sub, map_sub, mul_sub, sub_mul, P.slope_mul, P.slope_mul]
    ring
  · rw [← norm_neg (P.e y + P.e x)]
    apply P.compare
    rw [map_neg, map_neg, map_add, map_add, mul_neg, mul_add, sub_mul, P.slope_mul, P.slope_mul]
    ring

end CenterLift

end
end LedrappierYoung.Vertical
