module

public import Mathlib

@[expose] public section

/-!
# Coupled holomorphic error estimates

For the graph corrections in §3 the two error derivatives are bounded by
Lr and Ls times the sum of the errors and the small parameter η. Here the
holomorphic functions and those derivative inequalities are the inputs.
The mean value theorem and a maximum argument on every smaller closed
disk separate the two width factors. A Cauchy estimate in the physical
coordinate then gives all derivative bounds, with no ratio of the widths.
-/

noncomputable section

open Metric

namespace Billiards.Optics

/-- Error functions on the common parameter disk. -/
structure DiskErrors (P Q : ℂ → ℂ) (L r s η : ℝ) : Prop where
  left_zero : P 0 = 0
  right_zero : Q 0 = 0
  left_hol : ∀ z, ‖z‖ < 2 → DifferentiableAt ℂ P z
  right_hol : ∀ z, ‖z‖ < 2 → DifferentiableAt ℂ Q z
  left_ode : ∀ z, ‖z‖ < 2 → ‖deriv P z‖ ≤ L*r*(‖P z‖ + ‖Q z‖ + η)
  right_ode : ∀ z, ‖z‖ < 2 → ‖deriv Q z‖ ≤ L*s*(‖P z‖ + ‖Q z‖ + η)

variable {P Q : ℂ → ℂ} {L r s η : ℝ}

/-- The two C⁰ estimates on the whole open disk, with separate widths. -/
theorem DiskErrors.bound (h : DiskErrors P Q L r s η)
    (hL : 0 ≤ L) (hr : 0 < r) (hs : 0 < s) (hη : 0 ≤ η)
    (hsmall : 2*L*(r+s) ≤ (1:ℝ)/2) {z : ℂ} (hz : ‖z‖ < 2) :
    ‖P z‖ ≤ 4*L*r*η ∧ ‖Q z‖ ≤ 4*L*s*η := by
  let K := closedBall (0:ℂ) ‖z‖
  have h0 : (0:ℂ) ∈ K := mem_closedBall_self (norm_nonneg _)
  have hzK : z ∈ K := by simp [K]
  have inside : ∀ w ∈ K, ‖w‖ < 2 := by
    intro w hw
    exact lt_of_le_of_lt (by simpa [K] using hw) hz
  have hp : ∀ w ∈ K, DifferentiableAt ℂ P w := fun w hw => h.left_hol w (inside w hw)
  have hq : ∀ w ∈ K, DifferentiableAt ℂ Q w := fun w hw => h.right_hol w (inside w hw)
  have cp : ContinuousOn P K := fun w hw => (hp w hw).continuousAt.continuousWithinAt
  have cq : ContinuousOn Q K := fun w hw => (hq w hw).continuousAt.continuousWithinAt
  obtain ⟨a,ha,hmax⟩ := (isCompact_closedBall (0:ℂ) ‖z‖).exists_isMaxOn
    ⟨0, h0⟩ (cp.norm.add cq.norm)
  let M := ‖P a‖ + ‖Q a‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hle (w : ℂ) (hw : w ∈ K) : ‖P w‖ + ‖Q w‖ + η ≤ M + η :=
    add_le_add (show ‖P w‖ + ‖Q w‖ ≤ M from hmax hw) le_rfl
  have hp' : ∀ w ∈ K, ‖deriv P w‖ ≤ L*r*(M+η) := by
    intro w hw
    exact (h.left_ode w (inside w hw)).trans (mul_le_mul_of_nonneg_left (hle w hw)
      (mul_nonneg hL hr.le))
  have hq' : ∀ w ∈ K, ‖deriv Q w‖ ≤ L*s*(M+η) := by
    intro w hw
    exact (h.right_ode w (inside w hw)).trans (mul_le_mul_of_nonneg_left (hle w hw)
      (mul_nonneg hL hs.le))
  have hc : Convex ℝ K := convex_closedBall _ _
  have ep (w : ℂ) (hw : w ∈ K) : ‖P w‖ ≤ L*r*(M+η)*2 := by
    have hm := hc.norm_image_sub_le_of_norm_deriv_le hp hp' h0 hw
    rw [h.left_zero, sub_zero, sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (inside w hw).le (by positivity))
  have eq (w : ℂ) (hw : w ∈ K) : ‖Q w‖ ≤ L*s*(M+η)*2 := by
    have hm := hc.norm_image_sub_le_of_norm_deriv_le hq hq' h0 hw
    rw [h.right_zero, sub_zero, sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (inside w hw).le (by positivity))
  have hsum : M ≤ 2*L*(r+s)*(M+η) := by
    calc
      _ ≤ L*r*(M+η)*2 + L*s*(M+η)*2 := add_le_add (ep a ha) (eq a ha)
      _ = _ := by ring
  have hm : M ≤ η := by
    linarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ M+η by positivity)]
  constructor
  · linarith [ep z hzK, mul_le_mul_of_nonneg_left hm (mul_nonneg hL hr.le)]
  · linarith [eq z hzK, mul_le_mul_of_nonneg_left hm (mul_nonneg hL hs.le)]

/-- The physical-coordinate correction obtained by undoing the common
beam parameter. -/
def unscale (P : ℂ → ℂ) (a : ℂ) (r : ℝ) (y : ℂ) : ℂ := P ((y-a)/(r:ℂ))

theorem unscale_estimate (hhol : ∀ z, ‖z‖ < 2 → DifferentiableAt ℂ P z)
    (hr : 0 < r) {C : ℝ} (hb : ∀ z, ‖z‖ < 2 → ‖P z‖ ≤ C)
    {a y : ℂ} (hy : ‖y-a‖ ≤ 5*r/4) (n : ℕ) :
    ‖iteratedDeriv n (unscale P a r) y‖ ≤ n.factorial * C / (r/2)^n := by
  have hz (z : ℂ) (h : z ∈ closedBall y (r/2)) : ‖(z-a)/(r:ℂ)‖ < 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_iff₀ hr]
    rw [mem_closedBall, dist_eq_norm] at h
    linarith [norm_sub_le_norm_sub_add_norm_sub z y a]
  have hd (z : ℂ) (h : z ∈ closedBall y (r/2)) :
      DifferentiableAt ℂ (unscale P a r) z := by
    have ht : DifferentiableAt ℂ (fun w : ℂ => (w-a)/(r:ℂ)) z :=
      (differentiableAt_id.sub_const a).div_const _
    exact (hhol _ (hz z h)).comp z ht
  have hc : DiffContOnCl ℂ (unscale P a r) (ball y (r/2)) :=
    ⟨fun z h => (hd z (ball_subset_closedBall h)).differentiableWithinAt,
     fun z h => (hd z (closure_ball_subset_closedBall h)).continuousAt.continuousWithinAt⟩
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) hc
  intro z h
  exact hb _ (hz z (sphere_subset_closedBall h))

/-- All derivative orders on the two enlarged beams. The output factors
are proportional to r^(1-n) and s^(1-n), respectively. -/
theorem DiskErrors.derivative_bounds (h : DiskErrors P Q L r s η)
    (hL : 0 ≤ L) (hr : 0 < r) (hs : 0 < s) (hη : 0 ≤ η)
    (hsmall : 2*L*(r+s) ≤ (1:ℝ)/2) {a b y z : ℂ}
    (hy : ‖y-a‖ ≤ 5*r/4) (hz : ‖z-b‖ ≤ 5*s/4) (n : ℕ) :
    ‖iteratedDeriv n (unscale P a r) y‖ ≤ n.factorial * (4*L*r*η) / (r/2)^n ∧
    ‖iteratedDeriv n (unscale Q b s) z‖ ≤ n.factorial * (4*L*s*η) / (s/2)^n :=
  ⟨unscale_estimate h.left_hol hr
      (fun _ hw => (h.bound hL hr hs hη hsmall hw).1) hy n,
   unscale_estimate h.right_hol hs
      (fun _ hw => (h.bound hL hr hs hη hsmall hw).2) hz n⟩

end Billiards.Optics
