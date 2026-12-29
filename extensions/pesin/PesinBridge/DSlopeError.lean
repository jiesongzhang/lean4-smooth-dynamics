module

public import PesinBridge.DSlopeSum
import Mathlib.Tactic.Linarith

/-!
# Projective denominator errors and positivity of the slope constants
-/

@[expose] public section

namespace InvariantGraphs.SlopeSum

variable {C D M q θ L : ℝ}

/-- The row and denominator errors of a projective step enter linearly
when the output is known to lie in a bounded chart. -/
theorem signed_error {v v' b u c δ : ℝ}
    (hv : |v'| ≤ M) (hu : |u| ≤ δ) (hc : |c| ≤ δ)
    (hn : 1 + c ≠ 0) (he : v' = (b * v + u) / (1 + c)) :
    |v' - b * v| ≤ (1+M) * δ := by
  have hM := (abs_nonneg _).trans hv
  have heq : v' - b * v = u - v' * c := by linarith only [(eq_div_iff hn).mp he]
  rw [heq]
  apply (abs_sub _ _).trans
  rw [abs_mul, add_mul, one_mul]
  exact add_le_add hu (mul_le_mul hv hc (abs_nonneg _) hM)

/-- Conversion of signed errors for a dominated component. -/
theorem stable_step {v v' b δ : ℝ} (hb : |b| ≤ θ) (he : |v' - b * v| ≤ δ) :
    |v'| ≤ θ * |v| + δ := by
  have h := (abs_abs_sub_abs_le_abs_sub _ _).trans he
  rw [abs_mul] at h
  exact (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp h).1).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) _)

theorem upperK_pos (hL : 0 < L) (hD : 0 ≤ D) (hlt : θ < 1) :
    0 < upperK L D θ M C :=
  mul_pos hL ((add_pos_of_pos_of_nonneg one_pos
    (div_nonneg hD (sub_nonneg.mpr hlt.le))).trans_le (le_max_left _ _))

theorem lowerK_pos (hL : 0 < L) : 0 < lowerK L :=
  mul_pos zero_lt_two (pow_pos hL _)

theorem lowerB_pos (hL : 0 < L) (hD : 0 ≤ D) (hlt : θ < 1)
    (hC : 0 ≤ C) (hqlt : q < 1) : 0 < lowerB L D θ C q :=
  mul_pos hL (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg hD (sub_nonneg.mpr hlt.le)))
    (div_nonneg hC (sub_nonneg.mpr hqlt.le)))

end InvariantGraphs.SlopeSum
