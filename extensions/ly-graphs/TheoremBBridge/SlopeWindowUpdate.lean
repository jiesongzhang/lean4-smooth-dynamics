import TheoremBBridge.SlopeWindowResidual

/-!
# The graph transform contracts the unit ball

A row error at most δ contributes at most 3δ to the Lipschitz
constant in the numerator. The larger modulus in every pair is
the denominator. In particular the centre chart works although
the central eigenvalue has modulus one.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone

variable {X : Type} {f : X ≃ X} {r : Fin 3 → ℝ} {δ γ : ℝ}
variable {D : X → Coeff →L[ℝ] Coeff} {i j : Fin 3} {p q : X → Coeff}
variable {K : ℝ} (H : Narrow D r δ γ)
    (hK : ∀ i j, i < j → |r i| + 3 * δ ≤ K * |r j|)

private theorem ratio {a b u v c e d : ℝ}
    (hb : b ≠ 0) (hk : |a| + 3 * δ ≤ K * |b|) (hd : 0 ≤ d)
    (hu : |u-v| ≤ d) (hc : |c-e| ≤ 3 * δ * d) :
    |(a * u + c) / b - (a * v + e) / b| ≤ K * d := by
  rw [← sub_div,abs_div,div_le_iff₀ (abs_pos.mpr hb),add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hc).trans ?_
  rw [← add_mul,mul_right_comm K]
  exact mul_le_mul_of_nonneg_right hk hd

include H hK in
theorem update_lip (hp : ∀ x, ‖p x‖ ≤ 1) (hq : ∀ x, ‖q x‖ ≤ 1)
    {d : ℝ} (hd : ∀ x, ‖p x - q x‖ ≤ d) (hk : 0 ≤ K)
    (f : X ≃ X) (j : Fin 3) (x : X) (i : Fin 3) :
    |update f D r j p x i - update f D r j q x i| ≤ K * d := by
  have hd' := (norm_nonneg _).trans (hd x)
  have hu (y : X) : |p y i - q y i| ≤ d := (coeff_le _ _).trans (hd y)
  have hc := H.correction_le hp hq hd f j
  unfold update
  split
  · rename_i hi
    exact ratio (H.nonzero hi) (hK _ _ hi) hd' (hu _) (hc _ _)
  split
  · rename_i hi
    rw [sub_eq_add_neg (r j * _), sub_eq_add_neg (r j * _)]
    refine ratio (H.nonzero hi) (hK _ _ hi) hd' (hu _) ?_
    rw [neg_sub_neg,abs_sub_comm]
    exact hc _ _
  rw [sub_self,abs_zero]
  exact mul_nonneg hk hd'

include H hK in
theorem update_le (hp : ∀ x, ‖p x‖ ≤ 1) (hk : 0 ≤ K) (hk' : K < 1)
    (f : X ≃ X) (j : Fin 3) (x : X) : ‖update f D r j p x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  by_cases hi : i = j
  · simp [update,hi]
  have h₀ : update f D r j (fun _ => 0) x i = 0 := by
    rcases lt_or_gt_of_ne hi with h | h <;> simp [update,correction,rowError,h,h.not_gt]
  have h := update_lip H hK hp (q := fun _ => 0) (by simp) (d := 1)
    (fun y => by simpa using hp y) hk f j x i
  rw [h₀,sub_zero,mul_one] at h
  exact h.trans hk'.le

include H in
theorem update_fixed [TopologicalSpace X] (hc : Continuous p) (hp : ∀ x, ‖p x‖ ≤ 1)
    (h : ∀ x i, update f D r j p x i = p x i) : Line f D j p := by
  have hj (x) : p x j = 1 := by simpa [update] using (h x j).symm
  have hn (x) := (hp x).antisymm
    (show 1 ≤ ‖p x‖ from by simpa [hj] using coeff_le (p x) j)
  refine ⟨hc,hn,hj,?_⟩
  intro x
  ext i
  rw [Pi.smul_apply,smul_eq_mul]
  rcases lt_trichotomy i j with hi | rfl | hi
  · have hh := h (f x) i
    rw [update,ite_eq_left hi, f.symm_apply_apply,div_eq_iff (H.nonzero hi),
      correction,rowError,rowError,hj] at hh
    linarith
  · rw [hj,mul_one]
  have hh := h x i
  rw [update,ite_eq_right hi.not_gt,ite_eq_left hi,div_eq_iff (H.nonzero hi),
    correction,rowError,rowError,hj] at hh
  linarith

end LedrappierYoung.StrongArc.Cone
