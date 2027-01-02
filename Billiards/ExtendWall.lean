module

public import Billiards.Extension

/-! # The extended graph agrees with its prescribed arc -/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Set
open scoped ContDiff

theorem variation_origin {g v : ℝ → ℝ} (h : ∀ t, HasDerivAt g (v t) t) (x : ℝ) :
    ∃ u ∈ Icc (min 0 x) (max 0 x), g x - g 0 = v u * x := by
  rcases lt_trichotomy 0 x with h₁|h₁|h₁
  · obtain ⟨u,hu,he⟩ := variation h h₁
    rw [min_eq_left h₁.le,max_eq_right h₁.le]
    exact ⟨u,Ioo_subset_Icc_self hu,by simpa using he⟩
  · subst x
    exact ⟨0,by simp,by simp⟩
  · obtain ⟨u,hu,he⟩ := variation h h₁
    rw [min_eq_right h₁.le,max_eq_left h₁.le]
    exact ⟨u,Ioo_subset_Icc_self hu,by linarith⟩

theorem abs_between {x y : ℝ} (hy : y ∈ Icc (min 0 x) (max 0 x)) : |y| ≤ |x| := by
  apply abs_le.mpr
  exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg x)) (neg_abs_le x)).trans hy.1,
    hy.2.trans (max_le (abs_nonneg x) (le_abs_self _))⟩

theorem equal_at_zero {F g : ℝ → ℝ} {a : ℝ} (h₀ : F 0 = g 0)
    (h : ∀ t, |t| ≤ a → HasDerivAt (F-g) 0 t) {x : ℝ} (hx : |x| ≤ a) : F x = g x := by
  let u := min 0 x
  let v := max 0 x
  have hh : ∀ t ∈ Icc u v, HasDerivAt (F-g) 0 t := fun t ht ↦ h t ((abs_between ht).trans hx)
  by_cases he : x = 0
  · rwa [he]
  have hu : u < v := lt_of_le_of_ne (min_le_max _ _) (by
    unfold u v
    intro e
    exact he (le_antisymm ((le_max_right _ _).trans (e.ge.trans (min_le_left _ _)))
      ((le_max_left _ _).trans (e.ge.trans (min_le_right _ _)))))
  obtain ⟨t,_,hd⟩ := exists_hasDerivAt_eq_slope (F-g) (fun _ ↦ 0) hu
    (fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hh t (Ioo_subset_Icc_self ht))
  have eq := (eq_div_iff (sub_ne_zero.mpr hu.ne')).mp hd
  simp only [Pi.sub_apply,zero_mul,u,v] at eq
  rcases le_total 0 x with hx'|hx'
  · rw [min_eq_left hx',max_eq_right hx',h₀] at eq
    linarith
  · rw [min_eq_right hx',max_eq_left hx',h₀] at eq
    linarith

@[simp] theorem extend_zero (J : Collar) (g : ℝ → ℝ) : extendGraph J g 0 = g 0 :=
  by simp [extendGraph]

namespace Arc
variable {J : Collar} {g : ℝ → ℝ} (h : Arc J g)
include h

theorem exact_on {x : ℝ} (hx : |x| ≤ J.a) : extendGraph J g x = g x := by
  apply equal_at_zero (extend_zero J g) _ hx
  intro t ht
  have hg := ((h.smooth t (ht.trans J.gap.le)).differentiableAt (by simp)).hasDerivAt
  have hs := (h.extended_deriv t).sub hg
  simpa only [velocity,J.exact_clip ht,sub_self,zero_div,add_zero] using hs

theorem upper (x : ℝ) (hx : |x| ≤ 11/10) : extendGraph J g x ≤ -1/10 := by
  obtain ⟨u,hu,he⟩ := variation_origin h.extended_deriv x
  rw [extend_zero] at he
  have hv := h.velocity_bound ((abs_between hu).trans hx)
  have hl := mul_le_mul hv hx (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hl
  linarith [(abs_le.mp h.center).2,(abs_le.mp hl).2]

theorem lower (x : ℝ) : -11/10 - 3/4 * |x| ≤ extendGraph J g x := by
  obtain ⟨u,hu,he⟩ := variation_origin h.extended_deriv x
  rw [extend_zero] at he
  have hm := strictMono_of_deriv_pos h.extended_second
  have hm' : Monotone (velocity J g) := by
    rw [← show deriv (extendGraph J g) = velocity J g from funext fun t ↦ (h.extended_deriv t).deriv]
    exact hm.monotone
  have hv : velocity J g 0 * x ≤ velocity J g u * x := by
    rcases le_total 0 x with h₁|h₁
    · rw [min_eq_left h₁] at hu
      exact mul_le_mul_of_nonneg_right (hm' hu.1) h₁
    · rw [max_eq_left h₁] at hu
      exact mul_le_mul_of_nonpos_right (hm' hu.2) h₁
  have hb := mul_le_mul_of_nonneg_right (h.velocity_bound (x := 0) (by norm_num)) (abs_nonneg x)
  rw [← abs_mul] at hb
  linarith [(abs_le.mp h.center).1,(abs_le.mp hb).1]

def wall (h : Arc J g) : Wall where
  g := extendGraph J g
  smooth := h.extended_smooth
  second := h.extended_second
  upper := h.upper
  lower := h.lower

end Arc
end Billiards.Rounding
