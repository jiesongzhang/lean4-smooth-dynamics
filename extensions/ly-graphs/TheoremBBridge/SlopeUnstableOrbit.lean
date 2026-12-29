import TheoremBBridge.SlopeUnstableFixed

/-! Weighted graph coordinate and uniqueness of bounded backward differences. -/

open MeasureTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Backward

noncomputable section


variable {B : ℕ → Coeff → Coeff} {ρ a K s t : ℝ}

variable (H : Bounds B ρ a K)
include H

theorem orbit_height (s : ℝ) : orbit H s 0 2 = s := by
  have h := congrFun (orbit_eq H s 0) 2
  simpa [step,fastStep] using h.symm

theorem orbit_rec (s : ℝ) (n : ℕ) :
    B n (orbit H s (n+1)) = ρ • orbit H s n := by
  ext i
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = 2
  · subst i
    have h := congrFun (orbit_eq H s (n+1)) 2
    rw [step,ite_eq_left rfl,fastStep,div_eq_iff (abs_pos.mp (fast_pos H))] at h
    linarith
  have h := congrFun (orbit_eq H s n) i
  rw [step,ite_eq_right hi,div_eq_iff (rho_pos H).ne'] at h
  exact h.trans (mul_comm _ _)

theorem orbit_unique {v : Seq} (h0 : v 0 2 = s)
    (h : ∀ n, B n (v (n+1)) = ρ • v n) : v = orbit H s := by
  apply (contracting H s).fixedPoint_unique
  ext n i
  change step B ρ a s v n i = v n i
  rw [step]
  split
  · subst i
    cases n with
    | zero => exact h0.symm
    | succ n =>
      rw [fastStep,h,Pi.smul_apply,smul_eq_mul,div_eq_iff (abs_pos.mp (fast_pos H))]
      ring
  rw [h,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ (rho_pos H).ne']

theorem orbit_zero : orbit H 0 = 0 := by
  symm
  refine orbit_unique H rfl fun n => ?_
  change B n 0 = ρ • (0 : Coeff)
  rw [H.zero,smul_zero]

theorem orbit_lip (s t : ℝ) : ‖orbit H s - orbit H t‖ ≤ |s-t| := by
  let d := ‖orbit H s - orbit H t‖
  have hh : d ≤ max |s-t| (K*d) := by
    refine (BoundedContinuousFunction.norm_le ((abs_nonneg _).trans (le_max_left _ _))).mpr ?_
    intro n
    have h := step_bound H (s := s) (t := t) (v := orbit H s) (w := orbit H t)
      (fun k => (orbit H s - orbit H t).norm_coe_le_norm k) n
    rw [orbit_eq,orbit_eq] at h
    exact h
  rcases le_max_iff.mp hh with h | h
  · exact h
  by_contra! hn
  have hp : 0 < d := (abs_nonneg _).trans_lt hn
  exact (lt_of_lt_of_eq (mul_lt_mul_of_pos_right H.small hp) (one_mul d)).not_ge h

theorem orbit_norm (s : ℝ) (n : ℕ) : ‖orbit H s n‖ ≤ |s| := by
  have h := orbit_lip H s 0
  rw [orbit_zero,sub_zero,sub_zero] at h
  exact ((orbit H s).norm_coe_le_norm n).trans h

end
end LedrappierYoung.StrongArc.Cone.Backward
