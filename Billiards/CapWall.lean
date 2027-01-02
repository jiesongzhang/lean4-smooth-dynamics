module

public import Billiards.ExtendWall

/-! # The circular caps as explicitly extended convex graphs -/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Real Filter
open scoped ContDiff Topology

def cap (ρ x : ℝ) := -1 - Real.sqrt (ρ^2-x^2)
def capCollar {ρ : ℝ} (hr : 0 < ρ) : Collar :=
  ⟨ρ/2,8*ρ/15,by linarith,by linarith⟩

variable {ρ x : ℝ}

theorem root_deriv (h : 0 < ρ^2-x^2) :
    HasDerivAt (fun t ↦ Real.sqrt (ρ^2-t^2)) (-x / Real.sqrt (ρ^2-x^2)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ ρ^2-y^2) (-(2*x)) x := by
    simpa using (((hasDerivAt_id' x).pow 2).const_sub (ρ^2))
  convert hd.sqrt h.ne' using 1
  ring

theorem cap_deriv (h : 0 < ρ^2-x^2) :
    HasDerivAt (cap ρ) (x / Real.sqrt (ρ^2-x^2)) x := by
  unfold cap
  have hh := (root_deriv h).const_sub (-1)
  rw [neg_div,neg_neg] at hh
  exact hh

theorem cap_second (h : 0 < ρ^2-x^2) : 0 < deriv (deriv (cap ρ)) x := by
  have hx := Real.sqrt_pos.mpr h
  have he : deriv (cap ρ) =ᶠ[𝓝 x] (fun t ↦ t / Real.sqrt (ρ^2-t^2)) := by
    have hn : ∀ᶠ t in 𝓝 x, 0 < ρ^2-t^2 :=
      (isOpen_lt continuous_const (by fun_prop : Continuous (fun t : ℝ ↦ ρ^2-t^2))).mem_nhds h
    exact hn.mono fun _ ht ↦ (cap_deriv ht).deriv
  rw [he.deriv_eq]
  change 0 < deriv ((fun t : ℝ ↦ t) / (fun t : ℝ ↦ Real.sqrt (ρ^2-t^2))) x
  rw [((hasDerivAt_id' x).div (root_deriv h) hx.ne').deriv]
  apply div_pos _ (by positivity)
  have h₁ : x * (-x / Real.sqrt (ρ^2-x^2)) ≤ 0 := by
    rw [← mul_div_assoc,mul_neg]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) hx.le
  linarith

theorem cap_arc (hr : 0 < ρ) (hs : ρ ≤ 1/1024) : Arc (capCollar hr) (cap ρ) := by
  have good (t : ℝ) (ht : |t| ≤ (capCollar hr).b) :
      0 < ρ^2-t^2 ∧ 4*ρ/5 ≤ Real.sqrt (ρ^2-t^2) := by
    change |t| ≤ 8*ρ/15 at ht
    have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hh
    have h : 0 < ρ^2-t^2 := by nlinarith [sq_pos_of_pos hr]
    exact ⟨h,by nlinarith [Real.sq_sqrt h.le,Real.sqrt_nonneg (ρ^2-t^2),sq_pos_of_pos hr]⟩
  refine ⟨?_,fun t ht ↦ cap_second (good t ht).1,?_,?_⟩
  · intro x hx
    have hd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ ρ^2-t^2) x := by fun_prop
    exact contDiffAt_const.sub (hd.sqrt (good x hx).1.ne')
  · intro x hx
    obtain ⟨h,hb⟩ := good x hx
    rw [(cap_deriv h).deriv,abs_div,abs_of_pos (Real.sqrt_pos.mpr h),
      div_le_iff₀ (Real.sqrt_pos.mpr h)]
    change |x| ≤ 8*ρ/15 at hx
    linarith
  · rw [cap, show (0:ℝ)^2 = 0 by norm_num,sub_zero, Real.sqrt_sq hr.le,abs_le]
    constructor <;> linarith

end Billiards.Rounding
