module

public import Billiards.OpticsGevreyClamp
public import Billiards.CapWall

/-! # Extension of short arcs with the simultaneous Gevrey cutoff -/

@[expose] public section
noncomputable section
namespace Billiards.Optics.Gevrey.Seal
open Real Set Rounding
open scoped ContDiff InnerProductSpace

def velocity (J : Collar) (g : ℝ → ℝ) (t : ℝ) :=
  deriv g (clamp J t) + (t-clamp J t)/32

def extendGraph (J : Collar) (g : ℝ → ℝ) (t : ℝ) :=
  g 0 + primitive (velocity J g) t

variable {J : Collar} {g : ℝ → ℝ} (h : Arc J g)
include h




theorem velocity_smooth : ContDiff ℝ ∞ (velocity J g) := by
  have ha : ContDiff ℝ ∞ (deriv g ∘ clamp J) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (show ContDiffAt ℝ ∞ (deriv g) (clamp J t) from (h.smooth _ (clamp_range J t)).derivWithin le_rfl).comp t (clamp_smooth J).contDiffAt
  exact ha.add ((contDiff_id.sub (clamp_smooth J)).div_const _)

theorem extended_smooth : ContDiff ℝ ∞ (extendGraph J g) :=
  contDiff_const.add (primitive_smooth (velocity_smooth h))

theorem extended_deriv (t : ℝ) : HasDerivAt (extendGraph J g) (velocity J g t) t :=
  (primitive_deriv (velocity_smooth h).continuous _).const_add _

theorem extended_second (t : ℝ) : 0 < deriv (deriv (extendGraph J g)) t := by
  have hd := ((show ContDiffAt ℝ ∞ (deriv g) (clamp J t) from (h.smooth _ (clamp_range J t)).derivWithin le_rfl).differentiableAt (by simp)).hasDerivAt
  have hs := clamp_deriv J t
  have hv : HasDerivAt (velocity J g)
      (deriv (deriv g) (clamp J t) * gate J t + (1-gate J t)/32) t :=
    (hd.comp t hs).add (((hasDerivAt_id' t).sub hs).div_const _)
  rw [show deriv (extendGraph J g) = velocity J g from funext fun x ↦ ((extended_deriv h) x).deriv,
    hv.deriv]
  have hp := h.curvature _ (clamp_range J t)
  have ha : 0 ≤ gate J t := (gate_range J _).1
  have hb : gate J t ≤ 1 := (gate_range J _).2
  rcases ha.eq_or_lt with e|e
  · rw [← e]; norm_num
  · exact add_pos_of_pos_of_nonneg (mul_pos hp e) (by linarith)

theorem velocity_bound {x : ℝ} (hx : |x| ≤ 11/10) : |velocity J g x| ≤ 3/4 := by
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 32)]
  linarith [h.slope _ (clamp_range J x),(abs_clamp J x).2]

omit h in
@[simp] theorem extend_zero (J : Collar) (g : ℝ → ℝ) : extendGraph J g 0 = g 0 :=
  by simp [extendGraph]


theorem exact_on {x : ℝ} (hx : |x| ≤ J.a) : extendGraph J g x = g x := by
  apply equal_at_zero (extend_zero J g) _ hx
  intro t ht
  have hg := ((h.smooth t (ht.trans J.gap.le)).differentiableAt (by simp)).hasDerivAt
  have hs := ((extended_deriv h) t).sub hg
  simpa only [velocity,exact_clamp J ht,sub_self,zero_div,add_zero] using hs

theorem upper (x : ℝ) (hx : |x| ≤ 11/10) : extendGraph J g x ≤ -1/10 := by
  obtain ⟨u,hu,he⟩ := variation_origin (extended_deriv h) x
  rw [extend_zero] at he
  have hv := (velocity_bound h) ((abs_between hu).trans hx)
  have hl := mul_le_mul hv hx (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hl
  linarith [(abs_le.mp h.center).2,(abs_le.mp hl).2]

theorem lower (x : ℝ) : -11/10 - 3/4 * |x| ≤ extendGraph J g x := by
  obtain ⟨u,hu,he⟩ := variation_origin (extended_deriv h) x
  rw [extend_zero] at he
  have hm := strictMono_of_deriv_pos (extended_second h)
  have hm' : Monotone (velocity J g) := by
    rw [← show deriv (extendGraph J g) = velocity J g from funext fun t ↦ ((extended_deriv h) t).deriv]
    exact hm.monotone
  have hv : velocity J g 0 * x ≤ velocity J g u * x := by
    rcases le_total 0 x with h₁|h₁
    · rw [min_eq_left h₁] at hu
      exact mul_le_mul_of_nonneg_right (hm' hu.1) h₁
    · rw [max_eq_left h₁] at hu
      exact mul_le_mul_of_nonpos_right (hm' hu.2) h₁
  have hb := mul_le_mul_of_nonneg_right ((velocity_bound h) (x := 0) (by norm_num)) (abs_nonneg x)
  rw [← abs_mul] at hb
  linarith [(abs_le.mp h.center).1,(abs_le.mp hb).1]

def wall (h : Arc J g) : Wall where
  g := extendGraph J g
  smooth := (extended_smooth h)
  second := (extended_second h)
  upper := (upper h)
  lower := (lower h)

end Billiards.Optics.Gevrey.Seal
