import TheoremBBridge.CUFixed

/-! The prescribed two coordinates parametrize all bounded scaled
trajectories. The solution depends nonexpansively on those coordinates. -/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.CU

noncomputable section

open Backward (Seq)

variable {B : ℕ → Coeff → Coeff} {r : Fin 3 → ℝ} {ρ K : ℝ} {s t : ℝ × ℝ}
variable (H : Bounds B ρ r K)
include H

theorem orbit_axes (s : ℝ × ℝ) : axes (orbit H s 0) = s := by
  rw [← orbit_eq H s 0]
  rfl

theorem orbit_rec (s : ℝ × ℝ) (n : ℕ) :
    B n (orbit H s (n+1)) = ρ • orbit H s n := by
  ext i
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = 0
  · subst i
    have h := congrFun (orbit_eq H s n) 0
    rw [step,ite_eq_left rfl,div_eq_iff H.rate.ne'] at h
    exact h.trans (mul_comm _ _)
  have h := congrFun (orbit_eq H s (n+1)) i
  rw [step,ite_eq_right hi,fastStep,div_eq_iff (abs_pos.mp (fast_pos H i hi))] at h
  linarith

theorem orbit_unique {v : Seq} (h0 : axes (v 0) = s)
    (h : ∀ n, B n (v (n+1)) = ρ • v n) : v = orbit H s := by
  apply (contracting H s).fixedPoint_unique
  ext n i
  change step B ρ r s v n i = v n i
  rw [step]
  split
  · subst i
    rw [h,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ H.rate.ne']
  · rename_i hi
    cases n with
    | zero => exact (axes_eq h0 i hi).symm
    | succ n =>
      rw [fastStep,h,Pi.smul_apply,smul_eq_mul,div_eq_iff (abs_pos.mp (fast_pos H i hi))]
      ring

theorem orbit_zero : orbit H 0 = 0 := by
  symm
  refine orbit_unique H rfl fun n => ?_
  change B n 0 = ρ • (0 : Coeff)
  rw [H.zero,smul_zero]

theorem orbit_lip (s t : ℝ × ℝ) : ‖orbit H s - orbit H t‖ ≤ ‖s-t‖ := by
  let d := ‖orbit H s - orbit H t‖
  have hh : d ≤ max ‖s-t‖ (K*d) := by
    refine (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (le_max_left _ _))).mpr ?_
    intro n
    have h := step_bound H (s := s) (t := t) (v := orbit H s) (w := orbit H t)
      (fun k => (orbit H s - orbit H t).norm_coe_le_norm k) n
    rw [orbit_eq,orbit_eq] at h
    exact h
  rcases le_max_iff.mp hh with h | h
  · exact h
  by_contra! hn
  have hp : 0 < d := (norm_nonneg _).trans_lt hn
  exact (lt_of_lt_of_eq (mul_lt_mul_of_pos_right H.small hp) (one_mul d)).not_ge h

theorem orbit_norm (s : ℝ × ℝ) (n : ℕ) : ‖orbit H s n‖ ≤ ‖s‖ := by
  have h := orbit_lip H s 0
  rw [orbit_zero,sub_zero,sub_zero] at h
  exact ((orbit H s).norm_coe_le_norm n).trans h

end
end LedrappierYoung.StrongArc.Cone.CU
