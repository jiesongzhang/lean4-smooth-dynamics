import TheoremBBridge.CLFixed

/-! Solving the rescaled orbit equation in both directions of time. -/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {ρ δ K s t : ℝ} {B : ℤ → Coeff → Coeff}
variable (G : Gap r ρ δ K) (H : Rows B r δ)
include G H

theorem orbit_height (s : ℝ) : orbit G H s 0 1 = s := by
  have h := congrFun (orbit_eq G H s 0) 1
  simpa [step] using h.symm

theorem orbit_rec (s : ℝ) (n : ℤ) :
    B n (orbit G H s n) = ratio ρ n • orbit G H s (n+1) := by
  ext i
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = 2 ∨ i = 1 ∧ n < 0
  · have h := congrFun (orbit_eq G H s n) i
    rw [step,ite_eq_right (by omega),ite_eq_right (by omega),div_eq_iff (abs_pos.mp (G.nonzero hi))] at h
    linarith
  have h := congrFun (orbit_eq G H s (n+1)) i
  rw [step,ite_eq_right (by omega),ite_eq_left (by omega),add_sub_cancel_right,
    div_eq_iff (ratio_pos G.rate n).ne'] at h
  exact h.trans (mul_comm _ _)

theorem orbit_unique {v : Seq} (h0 : v 0 1 = s)
    (h : ∀ n, B n (v n) = ratio ρ n • v (n+1)) : v = orbit G H s := by
  apply (contracting G H s).fixedPoint_unique
  ext n i
  change step B r ρ s v n i = v n i
  rw [step]
  split
  · rename_i hn
    rw [hn.1,hn.2,h0]
  split
  · rw [h,sub_add_cancel,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _
      (ratio_pos G.rate _).ne']
  have hi : i = 2 ∨ i = 1 ∧ n < 0 := by omega
  rw [h,Pi.smul_apply,smul_eq_mul,div_eq_iff (abs_pos.mp (G.nonzero hi))]
  ring

theorem orbit_zero : orbit G H 0 = 0 := by
  symm
  refine orbit_unique G H rfl fun n => ?_
  change B n 0 = ratio ρ n • (0 : Coeff)
  rw [H.zero,smul_zero]

theorem orbit_lip (s t : ℝ) : ‖orbit G H s - orbit G H t‖ ≤ |s-t| := by
  let d := ‖orbit G H s - orbit G H t‖
  have hh : d ≤ max |s-t| (K*d) := by
    refine (BoundedContinuousFunction.norm_le ((abs_nonneg _).trans (le_max_left _ _))).mpr ?_
    intro n
    have h := step_bound G H (s := s) (t := t) (v := orbit G H s) (w := orbit G H t)
      (fun k => (orbit G H s - orbit G H t).norm_coe_le_norm k) n
    rw [orbit_eq,orbit_eq] at h
    exact h
  rcases le_max_iff.mp hh with h | h
  · exact h
  by_contra! hn
  have hp : 0 < d := (abs_nonneg _).trans_lt hn
  exact (lt_of_lt_of_eq (mul_lt_mul_of_pos_right G.small hp) (one_mul d)).not_ge h

theorem orbit_norm (s : ℝ) (n : ℤ) : ‖orbit G H s n‖ ≤ |s| := by
  have h := orbit_lip G H s 0
  rw [orbit_zero,sub_zero,sub_zero] at h
  exact ((orbit G H s).norm_coe_le_norm n).trans h

end
end LedrappierYoung.StrongArc.Cone.Center
