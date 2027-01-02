module

public import Mathlib

/-!
# An exact smooth maximum away from a narrow strip

Integrate a monotone smooth transition and translate the result so that
the two asymptotic lines are exactly 0 and x. This will allow the corners
between four extended graphs to be rounded while the optical arcs stay fixed.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open Real Set
open scoped ContDiff

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

@[simp] theorem primitive_zero (f : ℝ → ℝ) : primitive f 0 = 0 := by simp [primitive]

theorem primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (primitive f) := by
  have hd := primitive_deriv hf.continuous
  refine contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,?_⟩
  rw [show deriv (primitive f) = f from funext fun x ↦ (hd x).deriv]
  exact hf

theorem variation {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t) {a b : ℝ} (h : a < b) :
    ∃ u ∈ Ioo a b, f b - f a = g u * (b-a) := by
  have hc := continuous_iff_continuousAt.mpr (fun t ↦ (hf t).continuousAt)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun t _ ↦ hf t)
  exact ⟨u,hu,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩

def ramp := primitive smoothTransition
def offset := 1 - ramp 1

theorem ramp_deriv (t : ℝ) : HasDerivAt ramp (smoothTransition t) t :=
  primitive_deriv smoothTransition.continuous _

@[simp] theorem ramp_zero : ramp 0 = 0 := primitive_zero _

theorem ramp_smooth : ContDiff ℝ ∞ ramp := primitive_smooth smoothTransition.contDiff

theorem offset_range : offset ∈ Icc (0:ℝ) 1 := by
  obtain ⟨u,_,he⟩ := variation ramp_deriv zero_lt_one
  rw [ramp_zero] at he
  unfold offset
  constructor <;> linarith [smoothTransition.nonneg u,smoothTransition.le_one u]

theorem ramp_left {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  rcases hx.eq_or_lt with rfl|hx
  · exact ramp_zero
  obtain ⟨u,hu,he⟩ := variation ramp_deriv hx
  rw [ramp_zero,smoothTransition.zero_of_nonpos hu.2.le] at he
  linarith

theorem ramp_right {x : ℝ} (hx : 1 ≤ x) : ramp x = x - offset := by
  unfold offset
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx]; ring
  obtain ⟨u,hu,he⟩ := variation ramp_deriv hx
  rw [smoothTransition.one_of_one_le hu.1.le] at he
  linarith

def soft (r x : ℝ) := r * ramp (x/r + offset)
def weight (r x : ℝ) := smoothTransition (x/r + offset)
def smoothMax (r x y : ℝ) := y + soft r (x-y)

variable {r : ℝ}

theorem soft_smooth (r : ℝ) : ContDiff ℝ ∞ (soft r) :=
  contDiff_const.mul (ramp_smooth.comp ((contDiff_id.div_const r).add contDiff_const))

theorem weight_smooth (r : ℝ) : ContDiff ℝ ∞ (weight r) :=
  smoothTransition.contDiff.comp ((contDiff_id.div_const r).add contDiff_const)

theorem weight_mono (hr : 0 < r) : Monotone (weight r) :=
  fun _ _ h ↦ smoothTransition.monotone
    (add_le_add_left (div_le_div_of_nonneg_right h hr.le) _)

theorem weight_range (r t : ℝ) : weight r t ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem soft_deriv (hr : 0 < r) (x : ℝ) : HasDerivAt (soft r) (weight r x) x := by
  have h := ((hasDerivAt_id' x).div_const r).add_const offset
  have hd := ((ramp_deriv _).comp x h).const_mul r
  convert hd using 1
  · rfl
  · unfold weight
    field_simp

theorem soft_left (hr : 0 < r) {x : ℝ} (hx : x ≤ -r) : soft r x = 0 := by
  have hl : x/r ≤ -1 := (div_le_iff₀ hr).mpr (by linarith)
  unfold soft
  rw [ramp_left (by linarith [offset_range.2]),mul_zero]

theorem soft_right (hr : 0 < r) {x : ℝ} (hx : r ≤ x) : soft r x = x := by
  have hl : 1 ≤ x/r := (le_div_iff₀ hr).mpr (by linarith)
  unfold soft
  rw [ramp_right (by linarith [offset_range.1]),add_sub_cancel_right]
  field_simp

theorem soft_bounds (hr : 0 < r) (x : ℝ) : max 0 x ≤ soft r x ∧ soft r x ≤ max 0 x + r := by
  rcases le_or_gt x (-r) with hl|hl
  · rw [soft_left hr hl,max_eq_left (by linarith : x ≤ 0)]
    constructor <;> linarith
  rcases le_or_gt r x with hh|hh
  · rw [soft_right hr hh,max_eq_right (hr.le.trans hh)]
    constructor <;> linarith
  obtain ⟨u,hu,he⟩ := variation (soft_deriv hr) hl
  obtain ⟨v,hv,hf⟩ := variation (soft_deriv hr) hh
  rw [soft_left hr le_rfl] at he
  rw [soft_right hr le_rfl] at hf
  have h₁ := mul_nonneg (weight_range r u).1 (sub_nonneg.mpr hl.le)
  have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr hl.le) (weight_range r u).2
  have h₃ := mul_le_of_le_one_left (sub_nonneg.mpr hh.le) (weight_range r v).2
  exact ⟨max_le (by linarith) (by linarith),by linarith [le_max_right (0:ℝ) x]⟩

theorem left (hr : 0 < r) {x y : ℝ} (h : y+r ≤ x) : smoothMax r x y = x := by
  rw [smoothMax,soft_right hr (by linarith)]
  ring

theorem right (hr : 0 < r) {x y : ℝ} (h : x+r ≤ y) : smoothMax r x y = y := by
  rw [smoothMax,soft_left hr (by linarith),add_zero]

theorem bounds (hr : 0 < r) (x y : ℝ) :
    max x y ≤ smoothMax r x y ∧ smoothMax r x y ≤ max x y + r := by
  obtain ⟨h,h'⟩ := soft_bounds hr (x-y)
  rw [max_le_iff] at h
  unfold smoothMax
  refine ⟨max_le (by linarith [h.2]) (by linarith [h.1]),?_⟩
  rcases le_total x y with e|e
  · rw [max_eq_left (by linarith : x-y ≤ 0)] at h'
    linarith [le_max_right x y]
  · rw [max_eq_right (by linarith : 0 ≤ x-y)] at h'
    linarith [le_max_left x y]

end Billiards.Rounding
