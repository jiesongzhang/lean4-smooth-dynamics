module

public import Billiards.OpticsSides

@[expose] public section

/-!
# Exact reference graphs at zero cap radius

The limiting ODEs in §3 have explicit solutions. We verify their focus
identities, initial values, differential equations and curvature signs.
-/

noncomputable section
open scoped InnerProductSpace

namespace Billiards.Optics

def focus : ℝ := 1 + Real.sqrt 2

theorem focus_pos : 0 < focus := by unfold focus; positivity

theorem focus_sq : focus^2 = 2*focus + 1 := by
  unfold focus
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def leftGraph (y : ℝ) : ℝ := ((1-y)^2 - focus^2)/(2*focus)

def rightGraph (z : ℝ) : ℝ := -leftGraph (-z)

theorem left_initial : leftGraph 0 = -1 := by
  rw [leftGraph, div_eq_iff (by have := focus_pos; positivity)]
  linarith [focus_sq]

theorem right_initial : rightGraph 0 = 1 := by simp [rightGraph, left_initial]

theorem focus_shift (y : ℝ) : 0 < focus + leftGraph y := by
  have h := focus_pos
  have hid : focus + leftGraph y = (focus^2 + (1-y)^2)/(2*focus) := by
    unfold leftGraph
    field_simp
    ring
  rw [hid]
  positivity

theorem left_derivative (y : ℝ) :
    HasDerivAt leftGraph ((y-1)/focus) y := by
  have h := (((hasDerivAt_id' y).const_sub (1:ℝ)).pow 2).sub_const (focus^2)
  have hh := h.mul_const (2*focus)⁻¹
  convert hh using 1
  · funext x
    simp [leftGraph, div_eq_mul_inv]
  · have := focus_pos
    norm_num
    field_simp
    ring

theorem right_derivative (z : ℝ) :
    HasDerivAt rightGraph ((-z-1)/focus) z := by
  have h := ((left_derivative (-z)).comp z (hasDerivAt_id' z).neg).neg
  simp only [mul_neg, mul_one, neg_neg] at h
  exact h

theorem left_curvature (y : ℝ) : HasDerivAt (deriv leftGraph) (1/focus) y := by
  have h : deriv leftGraph = fun x => (x-1)/focus :=
    funext fun x => (left_derivative x).deriv
  rw [h]
  simpa only [div_eq_mul_inv] using (((hasDerivAt_id' y).sub_const 1).mul_const focus⁻¹)

theorem right_curvature (z : ℝ) : HasDerivAt (deriv rightGraph) (-1/focus) z := by
  have h : deriv rightGraph = fun x => (-x-1)/focus :=
    funext fun x => (right_derivative x).deriv
  rw [h]
  simpa only [div_eq_mul_inv, Pi.neg_apply] using (((hasDerivAt_id' z).neg.sub_const 1).mul_const focus⁻¹)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame

variable (f : Frame E)

def coord (x y : ℝ) : E := x • f.H + y • f.V

theorem coord_h (x y : ℝ) : ⟪f.coord x y, f.H⟫_ℝ = x := by
  rw [coord, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, f.h_unit, real_inner_comm f.H f.V, f.orth]
  ring

theorem coord_v (x y : ℝ) : ⟪f.coord x y, f.V⟫_ℝ = y := by
  rw [coord, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, f.v_unit, f.orth]
  ring

theorem coord_square (x y : ℝ) : ‖f.coord x y‖ ^ 2 = x^2 + y^2 := by
  rw [← real_inner_self_eq_norm_sq]
  calc
    _ = ⟪f.coord x y, x • f.H + y • f.V⟫_ℝ := rfl
    _ = _ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, coord_h, coord_v]
      ring

theorem left_chord (y : ℝ) :
    f.V - f.coord (leftGraph y) y = f.coord (-leftGraph y) (1-y) := by
  unfold coord
  rw [neg_smul, sub_smul, one_smul]
  abel

theorem right_chord (z : ℝ) :
    f.coord (rightGraph z) z - -f.V = f.V - f.coord (leftGraph (-z)) (-z) := by
  unfold coord rightGraph
  rw [neg_smul, neg_smul]
  abel

theorem parabola_distance (y : ℝ) :
    ‖f.coord (-leftGraph y) (1-y)‖ = focus + leftGraph y := by
  have hs : ‖f.coord (-leftGraph y) (1-y)‖^2 = (focus + leftGraph y)^2 := by
    rw [coord_square]
    have := focus_pos
    unfold leftGraph
    field_simp
    ring
  nlinarith [norm_nonneg (f.coord (-leftGraph y) (1-y)), focus_shift y]

theorem focus_identity (y : ℝ) :
    -leftGraph y + ‖f.V - f.coord (leftGraph y) y‖ = focus := by
  rw [left_chord, parabola_distance]
  ring

/-- The zero-radius initial direction has precisely the slope of the
left parabola. -/
theorem left_slope (y : ℝ) :
    f.slope (dir (f.V - f.coord (leftGraph y) y)) = (y-1)/focus := by
  rw [left_chord, slope, dir, parabola_distance, real_inner_smul_left,
    real_inner_smul_left, coord_h, coord_v]
  have hp := focus_shift y
  have hf := focus_pos
  have hd : 1 + (focus + leftGraph y)⁻¹ * -leftGraph y =
      focus / (focus + leftGraph y) := by
    field_simp
    ring
  rw [hd]
  field_simp
  ring

theorem left_ode (y : ℝ) :
    HasDerivAt leftGraph (f.slope (dir (f.V - f.coord (leftGraph y) y))) y := by
  rw [left_slope]
  exact left_derivative _

theorem right_ode (z : ℝ) :
    HasDerivAt rightGraph (f.slope (dir (f.coord (rightGraph z) z - -f.V))) z := by
  rw [right_chord, left_slope]
  exact right_derivative _

end Frame

end Billiards.Optics
