module

public import Billiards.Rounding

/-!
# A smooth clamp with derivative between zero and one

The integral of a cutoff is the identity on the plateau and constant
outside the support. Its image stays inside the interval where the
given optical graph is known.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Real Set
open scoped ContDiff

structure Collar where
  a : ℝ
  b : ℝ
  positive : 0 < a
  gap : a < b

namespace Collar
variable (J : Collar)

def cut : ContDiffBump (0:ℝ) := ⟨J.a,J.b,J.positive,J.gap⟩
def clip := primitive (⇑J.cut)

theorem clip_smooth : ContDiff ℝ ∞ J.clip :=
  primitive_smooth J.cut.contDiff

theorem clip_deriv (x : ℝ) : HasDerivAt J.clip (J.cut x) x :=
  primitive_deriv J.cut.continuous _

theorem dist_bound (x y : ℝ) (h : x ≤ y) : J.clip y - J.clip x ∈ Icc 0 (y-x) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨u,_,he⟩ := variation J.clip_deriv h
  rw [he]
  exact ⟨mul_nonneg J.cut.nonneg (sub_nonneg.mpr h.le),
    mul_le_of_le_one_left (sub_nonneg.mpr h.le) J.cut.le_one⟩

@[simp] theorem clip_zero : J.clip 0 = 0 := primitive_zero _

theorem abs_clip (x : ℝ) : |J.clip x| ≤ |x| ∧ |x-J.clip x| ≤ |x| := by
  rcases le_total 0 x with h|h
  · have hh := J.dist_bound _ _ h
    rw [J.clip_zero,sub_zero,sub_zero,mem_Icc] at hh
    rw [abs_of_nonneg h,abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr hh.2)]
    exact ⟨hh.2,sub_le_self _ hh.1⟩
  · have hh := J.dist_bound _ _ h
    rw [J.clip_zero,mem_Icc] at hh
    rw [abs_of_nonpos h,abs_of_nonpos (by linarith [hh.1] : J.clip x ≤ 0),
      abs_of_nonpos (by linarith [hh.2] : x-J.clip x ≤ 0)]
    constructor <;> linarith [hh.1,hh.2]

theorem clip_range (x : ℝ) : |J.clip x| ≤ J.b := by
  have hb := J.positive.trans J.gap
  rcases le_or_gt |x| J.b with h|h
  · exact (J.abs_clip x).1.trans h
  rw [lt_abs] at h
  rcases h with h|h
  · obtain ⟨u,hu,he⟩ := variation J.clip_deriv h
    have hz : J.cut u = 0 := J.cut.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero,abs_of_pos (hb.trans hu.1)]
      exact hu.1.le)
    rw [hz,zero_mul,sub_eq_zero] at he
    rw [he]
    exact (J.abs_clip _).1.trans_eq (abs_of_pos hb)
  · obtain ⟨u,hu,he⟩ := variation J.clip_deriv (show x < -J.b by linarith)
    have hz : J.cut u = 0 := J.cut.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero,abs_of_neg (lt_trans hu.2 (neg_neg_of_pos hb))]
      change J.b ≤ -u
      linarith [hu.2])
    rw [hz,zero_mul,sub_eq_zero] at he
    rw [← he]
    exact (J.abs_clip _).1.trans_eq (by rw [abs_neg,abs_of_pos hb])

theorem exact_clip {x : ℝ} (hx : |x| ≤ J.a) : J.clip x = x := by
  have on (u : ℝ) (hu : |u| ≤ J.a) : J.cut u = 1 :=
    J.cut.one_of_mem_closedBall (by rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]; exact hu)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  rcases lt_trichotomy 0 x with h|h|h
  · obtain ⟨u,hu,he⟩ := variation J.clip_deriv h
    rw [on u (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2,J.positive])),
      J.clip_zero] at he
    linarith
  · rw [← h,J.clip_zero]
  · obtain ⟨u,hu,he⟩ := variation J.clip_deriv h
    rw [on u (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2,J.positive])),
      J.clip_zero] at he
    linarith

end Collar
end Billiards.Rounding
