module

public import Billiards.EntropyPlane

/-! # Polar angles in the orthonormal frame -/

@[expose] public section
noncomputable section
namespace Billiards.Polar
open Optics Entropy Real Set
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def direction (f : Frame E) (t : ℝ) := f.coord (cos t) (sin t)

theorem smooth_direction (f : Frame E) : ContDiff ℝ ∞ (direction f) := by
  unfold direction Frame.coord
  fun_prop

theorem periodic_direction (f : Frame E) : Function.Periodic (direction f) (2*π) := by
  intro t
  simp only [direction,cos_add_two_pi,sin_add_two_pi]

theorem unit_direction (f : Frame E) (t : ℝ) : ‖direction f t‖ = 1 := by
  have he := f.coord_square (cos t) (sin t)
  rw [cos_sq_add_sin_sq] at he
  unfold direction
  nlinarith [norm_nonneg (f.coord (cos t) (sin t))]

theorem onto {f : Frame E} (full : Full f) {p : E} (hp : ‖p‖ = 1) :
    ∃ t, direction f t = p := by
  let x := ⟪p,f.H⟫_ℝ
  let y := ⟪p,f.V⟫_ℝ
  have he : f.coord x y = p := (full p).symm
  have hh := f.coord_square x y
  rw [he,hp,one_pow] at hh
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
  have hy : sin (arccos x) = |y| := by
    rw [sin_arccos,show 1-x^2 = y^2 by linarith,Real.sqrt_sq_eq_abs]
  rcases le_total 0 y with h|h
  · exact ⟨arccos x,by rw [direction,cos_arccos hx.1 hx.2,hy,abs_of_nonneg h,he]⟩
  · exact ⟨-arccos x,by rw [direction,cos_neg,cos_arccos hx.1 hx.2,sin_neg,hy,
      abs_of_nonpos h,neg_neg,he]⟩

theorem distinct (f : Frame E) {s t : ℝ} (hs : s < t) (ht : t < s+2*π) :
    direction f s ≠ direction f t := by
  intro e
  have hc := congrArg (fun p ↦ ⟪p,f.H⟫_ℝ) e
  have hn := congrArg (fun p ↦ ⟪p,f.V⟫_ℝ) e
  simp only [direction,f.coord_h,f.coord_v] at hc hn
  have he : cos (s-t) = 1 := by
    rw [cos_sub,hc,hn,← sq,← sq,cos_sq_add_sin_sq]
  have hh := (cos_eq_one_iff_of_lt_of_lt (x := s-t) (by linarith) (by linarith [pi_pos])).mp he
  linarith

variable (f : Frame E) (r : ℝ → ℝ)

def curve (t : ℝ) := r t • direction f t

theorem norm_curve (hp : ∀ t, 0 < r t) (t : ℝ) : ‖curve f r t‖ = r t := by
  rw [curve,norm_smul,Real.norm_eq_abs,abs_of_pos (hp _),unit_direction,mul_one]

theorem simple (hp : ∀ t, 0 < r t) {s t : ℝ} (hs : s < t) (ht : t < s+2*π) :
    curve f r s ≠ curve f r t := by
  intro e
  have he : r s = r t := by rw [← norm_curve f r hp s,← norm_curve f r hp t,e]
  rw [curve,curve,he] at e
  exact distinct f hs ht (smul_right_injective _ (hp t).ne' e)

theorem regular (hp : ∀ t, 0 < r t) (hr : ContDiff ℝ ∞ r) (t : ℝ) :
    deriv (curve f r) t ≠ 0 := by
  have h := (hr.differentiable (by simp) t).hasDerivAt
  have hu := ((Real.hasDerivAt_cos t).smul_const f.H).add
    ((Real.hasDerivAt_sin t).smul_const f.V)
  have he : HasDerivAt (direction f) (f.coord (-sin t) (cos t)) t := hu
  have hd := (h.smul he).deriv
  change deriv (curve f r) t = _ at hd
  rw [hd]
  intro hz
  have hx := congrArg (fun v ↦ ⟪v,f.H⟫_ℝ) hz
  have hy := congrArg (fun v ↦ ⟪v,f.V⟫_ℝ) hz
  simp only [direction,inner_add_left,real_inner_smul_left,f.coord_h,f.coord_v,
    inner_zero_left] at hx hy
  apply (hp t).ne'
  linear_combination cos t * hy - sin t * hx - r t * Real.sin_sq_add_cos_sq t

end Billiards.Polar
