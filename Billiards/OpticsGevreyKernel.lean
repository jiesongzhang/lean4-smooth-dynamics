module

public import Billiards.Restriction

@[expose] public section

/-!
# The double-exponential cutoff germ

A disk of radius x²/8 keeps the change in the reciprocal below 1/4.
In that disk the inner exponential stays in a fixed angular sector.
The resulting Cauchy estimate is uniform on the positive unit interval.
-/

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff

namespace Billiards.Optics.Gevrey

def germ (x : ℝ) := if 0 < x then Real.exp (-Real.exp x⁻¹) else 0
def kernel (z : ℂ) := Complex.exp (-Complex.exp z⁻¹)
def damping := Real.exp (-1)/2

theorem damping_pos : 0 < damping := by unfold damping; positivity

theorem reciprocal_disk {x : ℝ} (hx : 0 < x) (hu : x ≤ 1)
    {z : ℂ} (hz : ‖z-(x:ℂ)‖ ≤ x^2/8) :
    z ≠ 0 ∧ ‖z⁻¹ - ((x⁻¹:ℝ):ℂ)‖ ≤ (1:ℝ)/4 := by
  have hc : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  have hl : x/2 ≤ ‖z‖ := by
    have ht := norm_sub_norm_le (x:ℂ) z
    rw [hc,norm_sub_rev] at ht
    nlinarith
  have hn : 0 < ‖z‖ := by linarith
  have hp := norm_pos_iff.mp hn
  refine ⟨hp,?_⟩
  rw [Complex.ofReal_inv,inv_sub_inv hp (show (x:ℂ) ≠ 0 by exact_mod_cast hx.ne'),
    norm_div,norm_mul,hc,norm_sub_rev,div_le_iff₀ (by positivity : 0 < ‖z‖ * x)]
  nlinarith

theorem kernel_bound {x : ℝ} {z : ℂ}
    (h : ‖z⁻¹ - ((x⁻¹:ℝ):ℂ)‖ ≤ (1:ℝ)/4) :
    ‖kernel z‖ ≤ Real.exp (-(damping*Real.exp x⁻¹)) := by
  have ha := (Complex.abs_re_le_norm _).trans h
  have hb := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re,Complex.ofReal_re] at ha
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hb
  have he : Real.exp (-1) * Real.exp x⁻¹ ≤ Real.exp (z⁻¹).re := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [abs_le.mp ha]
  have hs : (1:ℝ)/2 ≤ Real.cos (z⁻¹).im := by
    have hsq : (z⁻¹).im ^ 2 ≤ (1/4:ℝ)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb _
    linarith [Real.one_sub_sq_div_two_le_cos (x := (z⁻¹).im)]
  rw [kernel,Complex.norm_exp,Complex.neg_re,Complex.exp_re,Real.exp_le_exp,neg_le_neg_iff]
  exact le_trans (by unfold damping; exact le_of_eq (by ring))
    (mul_le_mul he hs (by norm_num) (Real.exp_pos _).le)

theorem kernel_hol {z : ℂ} (h : z ≠ 0) : DifferentiableAt ℂ kernel z := by
  unfold kernel
  fun_prop

theorem kernel_analytic {z : ℂ} (h : z ≠ 0) : AnalyticAt ℂ kernel z :=
  DifferentiableOn.analyticAt (s := {0}ᶜ)
    (fun _ hn => (kernel_hol hn).differentiableWithinAt)
    (isClosed_singleton.isOpen_compl.mem_nhds h)

theorem germ_pos {x : ℝ} (hx : 0 < x) :
    germ =ᶠ[𝓝 x] Gluing.traceReal kernel := by
  filter_upwards [lt_mem_nhds hx] with y hy
  change 0 < y at hy
  rw [germ,ite_eq_left hy,Gluing.traceReal,kernel,← Complex.ofReal_inv,
    ← Complex.ofReal_exp,← Complex.ofReal_neg,← Complex.ofReal_exp,Complex.ofReal_re]

theorem germ_neg {x : ℝ} (hx : x < 0) : germ =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
  filter_upwards [gt_mem_nhds hx] with y hy
  exact ite_eq_right (show ¬0 < y from not_lt.mpr (le_of_lt hy))

theorem germ_off_zero {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ germ x := by
  rcases hx.lt_or_gt with h|h
  · exact contDiffAt_const.congr_of_eventuallyEq (germ_neg h)
  · have ha := kernel_analytic (show (x:ℂ) ≠ 0 by exact_mod_cast hx)
    have hc : ContDiffAt ℝ ∞ (Gluing.traceReal kernel) x :=
      (show ContDiffAt ℂ ∞ _ _ from ha.contDiffAt).real_of_complex
    exact hc.congr_of_eventuallyEq (germ_pos h)

theorem cauchy {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) (j : ℕ) :
    ‖iteratedDeriv j germ x‖ ≤
      j.factorial * Real.exp (-(damping*Real.exp x⁻¹)) / (x^2/8)^j := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hd (z : ℂ) (hz : z ∈ closedBall (x:ℂ) (x^2/8)) : DifferentiableAt ℂ kernel z := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact kernel_hol (reciprocal_disk hx hu hz).1
  have hc : DiffContOnCl ℂ kernel (ball (x:ℂ) (x^2/8)) :=
    ⟨fun z h => (hd z (ball_subset_closedBall h)).differentiableWithinAt,
     fun z h => (hd z (closure_ball_subset_closedBall h)).continuousAt.continuousWithinAt⟩
  rw [(germ_pos hx).iteratedDeriv_eq j,Gluing.real_iterate _ _ (kernel_analytic hn),
    Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by positivity) hc
  intro z hz
  rw [mem_sphere,dist_eq_norm] at hz
  exact kernel_bound (reciprocal_disk hx hu hz.le).2

end Billiards.Optics.Gevrey
