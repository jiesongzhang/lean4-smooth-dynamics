module

public import Billiards.Restriction
public import Billiards.OpticsZeroReference

@[expose] public section

/-!
# Cauchy control of the first two real derivatives

A normalized disk of fixed width w is used for the reference arcs.
The smaller interval |y| ≤ w/4 allows the same physical-scale
restriction lemmas as for the branch cutoffs.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Billiards.Optics

variable {w x : ℝ} {P : ℂ → ℂ} {g b : ℝ → ℝ}

/-- A germ of the normalized correction at a physical point. -/
theorem relative_germ (hw : 0 < w) (hx : |x| ≤ w/4)
    (he : ∀ t ∈ Ioo (-2:ℝ) 2, P t = ((g (w*t)-b (w*t):ℝ):ℂ)) :
    g-b =ᶠ[𝓝 x] Gluing.traceReal (unscale P 0 w) := by
  have hx' : |x| < 2*w := by linarith
  filter_upwards [continuous_abs.continuousAt (gt_mem_nhds hx')] with y hy
  have hu : y/w ∈ Ioo (-2:ℝ) 2 := by
    apply abs_lt.mp
    rw [abs_div,abs_of_pos hw,div_lt_iff₀ hw]
    exact hy
  have hp := he (y/w) hu
  rw [mul_div_cancel₀ _ hw.ne'] at hp
  simp only [Pi.sub_apply,Gluing.traceReal,unscale,sub_zero,← Complex.ofReal_div,hp,
    Complex.ofReal_re]

theorem relative_bounds (hw : 0 < w) (hx : |x| ≤ w/4)
    (he : ∀ t ∈ Ioo (-2:ℝ) 2, P t = ((g (w*t)-b (w*t):ℝ):ℂ))
    (hp : ∀ z, ‖z‖ < 2 → DifferentiableAt ℂ P z)
    {M : ℝ} (hm : ∀ z, ‖z‖ < 2 → ‖P z‖ ≤ M)
    (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ g x ∧ ∀ n : ℕ,
      |iteratedDeriv n g x - iteratedDeriv n b x| ≤ n.factorial*M/(w/2)^n := by
  let I : Coding.Beam := ⟨0,w,hw⟩
  have hi : x ∈ I.enlarged := by
    change 0-w/4 ≤ x ∧ x ≤ 0+5*w/4
    constructor <;> linarith [abs_le.mp hx]
  have ha : AnalyticAt ℂ (unscale P 0 w) (x:ℂ) := by
    simpa [I] using Gluing.analytic_unscale P hp I hi
  have hf : ContDiffAt ℝ ∞ (Gluing.traceReal (unscale P 0 w)) x :=
    (show ContDiffAt ℂ ∞ _ _ from ha.contDiffAt).real_of_complex
  have heq := relative_germ hw hx he
  have hg : ContDiffAt ℝ ∞ g x := by
    simpa using (hf.congr_of_eventuallyEq heq).add hb
  refine ⟨hg,?_⟩
  intro n
  have hd : ‖(x:ℂ)-0‖ ≤ 5*w/4 := by
    rw [sub_zero,Complex.norm_real,Real.norm_eq_abs]
    linarith
  have hk : iteratedDeriv n (g-b) x = iteratedDeriv n g x - iteratedDeriv n b x :=
    iteratedDeriv_sub (hg.of_le (by simp)) (hb.of_le (by simp))
  rw [← hk,heq.iteratedDeriv_eq n,Gluing.real_iterate _ _ ha]
  exact (Complex.abs_re_le_norm _).trans (unscale_estimate hp hw hm hd n)

theorem first_two_bounds (hw : 0 < w) (hw' : w ≤ 1) (hx : |x| ≤ w/4)
    (he : ∀ t ∈ Ioo (-2:ℝ) 2, P t = ((g (w*t)-b (w*t):ℝ):ℂ))
    (hp : ∀ z, ‖z‖ < 2 → DifferentiableAt ℂ P z)
    {K ρ : ℝ} (hm : ∀ z, ‖z‖ < 2 → ‖P z‖ ≤ 4*K*w*(2*|ρ|))
    (hs : K*|ρ| ≤ w/4096) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ g x ∧ |deriv g x - deriv b x| ≤ 1/32 ∧
      |deriv (deriv g) x - deriv (deriv b) x| ≤ 1/32 := by
  obtain ⟨hg,h⟩ := relative_bounds hw hx he hp hm hb
  have ha := h 1
  have hc := h 2
  rw [iteratedDeriv_one, iteratedDeriv_one, pow_one] at ha
  have ht (u : ℝ → ℝ) : iteratedDeriv 2 u = deriv (deriv u) := by
    change iteratedDeriv (1+1) u = _
    rw [iteratedDeriv_succ,iteratedDeriv_one]
  rw [ht g,ht b] at hc
  refine ⟨hg,ha.trans ?_,hc.trans ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < w/2)]
    norm_num [Nat.factorial]
    linarith [mul_le_mul_of_nonneg_right hs hw.le, show w*w ≤ w by nlinarith]
  · rw [div_le_iff₀ (by positivity : 0 < (w/2)^2)]
    norm_num [Nat.factorial]
    nlinarith [mul_le_mul_of_nonneg_right hs hw.le]

end Billiards.Optics
