module

public import Billiards.Optics

@[expose] public section

/-!
# Side reflections and the change of scale

H is the rightward horizontal vector and V the upward vertical. The tangent
to a side graph at height y has the form s • H + V. A parallel beam travels
in direction -H before and after a chain. The same scalar equation gives
the graph slope at the two side impacts.
-/

noncomputable section
open scoped InnerProductSpace

namespace Billiards.Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthonormal pair. The side equations do not require any ambient
coordinates beyond their span. -/
structure Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  H : E
  V : E
  h_unit : ‖H‖ = 1
  v_unit : ‖V‖ = 1
  orth : ⟪H,V⟫_ℝ = 0

namespace Frame

variable (f : Frame E) {u w : E}

def slope (u : E) : ℝ := -⟪u,f.V⟫_ℝ / (1 + ⟪u,f.H⟫_ℝ)

def tangent (s : ℝ) : E := s • f.H + f.V

theorem slope_mul (hu : 0 ≤ ⟪u,f.H⟫_ℝ) :
    f.slope u * (1 + ⟪u,f.H⟫_ℝ) = -⟪u,f.V⟫_ℝ := by
  unfold slope
  exact div_mul_cancel₀ _ (by linarith)

theorem tangent_equation (hu : 0 ≤ ⟪u,f.H⟫_ℝ) (s : ℝ) :
    ⟪u + f.H, f.tangent s⟫_ℝ = 0 ↔ s = f.slope u := by
  rw [tangent, inner_add_right, real_inner_smul_right, inner_add_left, inner_add_left,
    real_inner_self_eq_norm_sq, f.h_unit, f.orth]
  unfold slope
  rw [eq_div_iff (by linarith : 1 + ⟪u,f.H⟫_ℝ ≠ 0)]
  constructor <;> intro h <;> linarith

theorem slope_abs (hu : 0 ≤ ⟪u,f.H⟫_ℝ) (hn : ‖u‖ ≤ 1) : |f.slope u| ≤ 1 := by
  have h := abs_real_inner_le_norm u f.V
  rw [f.v_unit, mul_one] at h
  rw [slope, abs_div, abs_neg, abs_of_pos (show 0 < 1 + ⟪u,f.H⟫_ℝ by linarith),
    div_le_iff₀ (by linarith : 0 < 1 + ⟪u,f.H⟫_ℝ)]
  linarith

theorem slope_lipschitz (hu : 0 ≤ ⟪u,f.H⟫_ℝ) (hw : 0 ≤ ⟪w,f.H⟫_ℝ)
    (hn : ‖w‖ ≤ 1) : |f.slope u - f.slope w| ≤ 2 * ‖u - w‖ := by
  have hh := abs_real_inner_le_norm (w-u) f.H
  have hv := abs_real_inner_le_norm (w-u) f.V
  rw [inner_sub_left, f.h_unit, mul_one, norm_sub_rev] at hh
  rw [inner_sub_left, f.v_unit, mul_one, norm_sub_rev] at hv
  have hid : (f.slope u - f.slope w) * (1 + ⟪u,f.H⟫_ℝ) =
      (⟪w,f.V⟫_ℝ - ⟪u,f.V⟫_ℝ) + f.slope w * (⟪w,f.H⟫_ℝ - ⟪u,f.H⟫_ℝ) := by
    linarith [f.slope_mul hu, f.slope_mul hw]
  calc
    _ ≤ |(f.slope u - f.slope w) * (1 + ⟪u,f.H⟫_ℝ)| := by
      rw [abs_mul, abs_of_pos (show 0 < 1 + ⟪u,f.H⟫_ℝ by linarith)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    _ ≤ |⟪w,f.V⟫_ℝ - ⟪u,f.V⟫_ℝ| +
        |f.slope w * (⟪w,f.H⟫_ℝ - ⟪u,f.H⟫_ℝ)| := by
      rw [hid]
      exact abs_add_le _ _
    _ ≤ ‖u - w‖ + 1 * ‖u - w‖ := by
      rw [abs_mul]
      exact add_le_add hv (mul_le_mul (f.slope_abs hw hn) hh (abs_nonneg _) zero_le_one)
    _ = _ := by ring

theorem turn_norm (hu : 0 ≤ ⟪u,f.H⟫_ℝ) (hn : ‖u‖ = 1) :
    1 ≤ ‖u + f.H‖ := by
  have h := norm_add_sq_real u f.H
  rw [hn, f.h_unit] at h
  nlinarith [norm_nonneg (u + f.H)]

theorem side_reflections (hu : 0 ≤ ⟪u,f.H⟫_ℝ) (hn : ‖u‖ = 1) :
    bounce (-f.H) (dir (-f.H - u)) = u ∧
    bounce u (dir (u + f.H)) = -f.H ∧
    ⟪u + f.H, f.tangent (f.slope u)⟫_ℝ = 0 := by
  have hp : 0 < ‖u + f.H‖ := lt_of_lt_of_le zero_lt_one (f.turn_norm hu hn)
  have hm : 0 < ‖-f.H + -u‖ := by
    rw [← neg_add, norm_neg, add_comm]
    exact hp
  refine ⟨?_, bounce_bisector hn f.h_unit hp, (f.tangent_equation hu _).2 rfl⟩
  have h₀ : ‖-f.H‖ = 1 := by rw [norm_neg, f.h_unit]
  have h₁ : ‖-u‖ = 1 := by rw [norm_neg, hn]
  rw [sub_eq_add_neg, bounce_bisector h₀ h₁ hm, neg_neg]

end Frame

/-- Recover the physical graph from a graph in the common time parameter. -/
def physical (p : ℝ → ℝ) (a r : ℝ) (y : ℝ) : ℝ := p ((y-a)/r)

theorem physical_value (p : ℝ → ℝ) (a t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    physical p a r (a + r*t) = p t := by
  rw [physical, show (a+r*t-a)/r = t from (div_eq_iff hr).2 (by ring)]

/-- The factor r in the parameterized ODE cancels exactly. -/
theorem physical_derivative {p : ℝ → ℝ} {r t s : ℝ} (a : ℝ) (hr : r ≠ 0)
    (hp : HasDerivAt p (r*s) t) : HasDerivAt (physical p a r) s (a + r*t) := by
  have hi : HasDerivAt (fun y => (y-a)/r) (1/r) (a + r*t) := by
    simpa only [div_eq_mul_inv] using
      (((hasDerivAt_id' (a + r*t)).sub_const a).mul_const r⁻¹)
  have hq : HasDerivAt p (r*s) ((a+r*t-a)/r) := by
    rw [show (a+r*t-a)/r = t from (div_eq_iff hr).2 (by ring)]
    exact hp
  have hg := hq.comp (a + r*t) hi
  rw [show r*s*(1/r) = s by field_simp] at hg
  exact hg

/-- Two separate graph-error estimates after absorbing the coupled
Picard terms. The width ratio r/s is unrestricted. -/
theorem coupled_estimate {D r s η p q : ℝ}
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsmall : D*(r+s) ≤ (1:ℝ)/2)
    (hl : p ≤ D*r*(p+q+η)) (hu : q ≤ D*s*(p+q+η)) :
    p ≤ 2*D*r*η ∧ q ≤ 2*D*s*η := by
  have hm := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ p+q+η by positivity)
  have ht : p+q ≤ η := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hD hr)]
  · linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hD hs)]

end Billiards.Optics
