module

public import Billiards.Extension
public import Billiards.OpticsSupply

/-!
# From the small smooth corrections to the two optical sides

The same numerical bound at orders zero, one and two gives the strip
bounds for the optical construction and strict curvature on both sides.
The functions only need to be smooth in the prescribed collar.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Optics Set
open scoped ContDiff ENat

variable {δ : ℝ} {A B U V : ℝ → ℝ}

structure Prepared (hδ : 0 < δ) (L R : ℝ → ℝ) : Prop where
  left : Arc (collar hδ) L
  right : Arc (collar hδ) (-R)
  nearL : ∀ y ∈ Ioo (-δ) δ, |L y + 1| + |y| ≤ 1/64
  nearR : ∀ y ∈ Ioo (-δ) δ, |R y - 1| + |y| ≤ 1/64

theorem arc_regular {hδ : 0 < δ} (h : Arc (collar hδ) A) :
    ContDiffOn ℝ 1 A (Icc (-δ) δ) := by
  intro x hx
  have hh : |x| ≤ 2*δ := by linarith [abs_le.mpr hx]
  exact ((h.smooth x hh).of_le (by norm_num : 1 ≤ (∞ : WithTop ℕ∞))).contDiffWithinAt

theorem arc_size {hδ : 0 < δ} (h : Arc (collar hδ) A)
    (hs : δ ≤ 1/1024) (h₀ : |A 0 + 1| ≤ 1/1024) {y : ℝ} (hy : y ∈ Ioo (-δ) δ) :
    |A y + 1| + |y| ≤ 1/64 := by
  have hm (u : ℝ) (hu : u ∈ Icc (-δ) δ) : |u| ≤ (collar hδ).b := by
    change |u| ≤ 2*δ
    linarith [abs_le.mpr hu]
  have hl := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ ((h.smooth t (hm t ht)).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)
    (fun t ht ↦ show ‖deriv A t‖ ≤ 2/3 by rw [Real.norm_eq_abs]; exact h.slope t (hm t ht))
    (show (0:ℝ) ∈ Icc (-δ) δ from ⟨by linarith,hδ.le⟩) (Ioo_subset_Icc_self hy)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hl
  have ht := abs_add_le (A y-A 0) (A 0+1)
  rw [← add_assoc, sub_add_cancel] at ht
  linarith [abs_lt.mpr hy]

theorem d2_eq (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
  rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]

theorem d2_add {x : ℝ} (ha : ContDiffAt ℝ ∞ A x) (hu : ContDiff ℝ ∞ U) :
    deriv (deriv (A+U)) x = deriv (deriv A) x + deriv (deriv U) x := by
  rw [← d2_eq,← d2_eq,← d2_eq]
  exact iteratedDeriv_add (ha.of_le (by norm_num)) (hu.contDiffAt.of_le (by norm_num))

theorem d2_neg (g : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (-g)) x = -deriv (deriv g) x := by
  rw [← d2_eq,← d2_eq,iteratedDeriv_neg]

theorem d1_neg (g : ℝ → ℝ) (x : ℝ) : deriv (-g) x = -deriv g x := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_neg 1 g x

theorem d1_add {x : ℝ} (ha : ContDiffAt ℝ ∞ A x) (hu : ContDiff ℝ ∞ U) :
    deriv (A+U) x = deriv A x + deriv U x :=
  ((ha.differentiableAt (by simp)).hasDerivAt.add
    (hu.differentiable (by simp) x).hasDerivAt).deriv

theorem prepare (hδ : 0 < δ) (hs : δ ≤ 1/1024) (ref : ReferenceArcs A B δ)
    (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V)
    (small : ∀ k ≤ 2, ∀ x, ‖iteratedDeriv k U x‖ < 1/1024 ∧
      ‖iteratedDeriv k V x‖ < 1/1024) : Prepared hδ (A+U) (B+V) := by
  have h₀ := small 0 (by norm_num) 0
  have h₁ x := small 1 (by norm_num) x
  have h₂ x := small 2 le_rfl x
  simp only [iteratedDeriv_zero,iteratedDeriv_one,d2_eq,Real.norm_eq_abs] at h₀ h₁ h₂
  have eL : |(A+U) 0 + 1| ≤ 1/1024 := by
    rw [Pi.add_apply,ref.left_zero,show -1+U 0+1 = U 0 by ring]
    exact h₀.1.le
  have eR : |(-(B+V)) 0 + 1| ≤ 1/1024 := by
    rw [Pi.neg_apply,Pi.add_apply,ref.right_zero,show -(1+V 0)+1 = -V 0 by ring,abs_neg]
    exact h₀.2.le
  have hl : Arc (collar hδ) (A+U) := by
    refine ⟨fun x hx ↦ (ref.left_smooth x hx).add hu.contDiffAt,?_,?_,by linarith⟩
    · intro x hx
      rw [d2_add (ref.left_smooth x hx) hu]
      linarith [ref.left_curvature x hx,(abs_lt.mp (h₂ x).1).1]
    · intro x hx
      rw [d1_add (ref.left_smooth x hx) hu]
      apply (abs_add_le _ _).trans
      linarith [ref.left_slope x hx,(h₁ x).1]
  have hr : Arc (collar hδ) (-(B+V)) := by
    refine ⟨fun x hx ↦ ((ref.right_smooth x hx).add hv.contDiffAt).neg,?_,?_,by linarith⟩
    · intro x hx
      rw [d2_neg,d2_add (ref.right_smooth x hx) hv]
      linarith [ref.right_curvature x hx,(abs_lt.mp (h₂ x).2).2]
    · intro x hx
      rw [d1_neg,abs_neg,d1_add (ref.right_smooth x hx) hv]
      apply (abs_add_le _ _).trans
      linarith [ref.right_slope x hx,(h₁ x).2]
  refine ⟨hl,hr,fun _ ↦ arc_size hl hs eL,?_⟩
  intro y hy
  have hh := arc_size hr hs eR hy
  rw [Pi.neg_apply,neg_add_eq_sub,abs_sub_comm] at hh
  exact hh

end Billiards.Rounding
