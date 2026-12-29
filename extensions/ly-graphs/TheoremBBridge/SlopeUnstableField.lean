import TheoremBBridge.SlopeUnstableModel

/-!
# Identification of the tangent and independence from a lift

The prescribed tangent vector field is normalized by its last
coordinate. Its weighted linearized orbit is bounded, hence unique.
-/

open MeasureTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Backward

noncomputable section

variable {B : ℕ → Coeff → Coeff} {ρ a K s t : ℝ}

variable {F : Coeff ≃ₜ Coeff} (H : Bounds (diff F) ρ a K) (hF : ContDiff ℝ 1 F)

include H hF

theorem field_eq (p : Coeff → Coeff) (hn : ∀ x, ‖p x‖ = 1) (hj : ∀ x, p x 2 = 1)
    (c : Coeff → ℝ) (hc : ∀ x, ρ ≤ |c x|)
    (he : ∀ x, fderiv ℝ F x (p x) = c x • p (F x)) (x : Coeff) :
    field H hF x = p x := by
  let y (n : ℕ) := F.symm^[n] x
  let d (n : ℕ) := ρ / c (y (n+1))
  let k (n : ℕ) := ∏ i ∈ Finset.range n, d i
  have hk (n : ℕ) : k (n+1) = k n * d n := Finset.prod_range_succ _ _
  have hp := rho_pos H
  have hd (n : ℕ) : |d n| ≤ 1 := by
    rw [show d n = ρ / c (y (n+1)) from rfl,abs_div,abs_of_pos hp]
    exact (div_le_one (hp.trans_le (hc _))).mpr (hc _)
  have hb (n : ℕ) : ‖k n • p (y n)‖ ≤ 1 := by
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs]
    induction n with
    | zero => simp [k]
    | succ n ih =>
      rw [hk,abs_mul]
      exact (mul_le_mul ih (hd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let v := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete _ _ hb
  have hv (n : ℕ) : v n = k n • p (y n) := rfl
  have heq : v = orbit (linear_bounds H hF x) 1 := by
    refine orbit_unique _ ?_ ?_
    · simp [hv,k,hj]
    intro n
    have hy : F (y (n+1)) = y n := by
      unfold y
      rw [Function.iterate_succ_apply',F.apply_symm_apply]
    change fderiv ℝ F (y (n+1)) (v (n+1)) = ρ • v n
    rw [hv,hv,map_smul,he,hy,hk,smul_smul,smul_smul,mul_assoc]
    have hh : d n * c (y (n+1)) = ρ :=
      div_mul_cancel₀ _ (abs_pos.mp (hp.trans_le (hc _)))
    rw [hh,mul_comm]
  rw [field,← heq,hv]
  simp [k,y]


omit hF in
theorem graph_fiber {M : Type} (π : Coeff → M)
    (hπ : ∀ x y, π x = π y → π (F.symm x) = π (F.symm y))
    (hd : ∀ x y, π x = π y → ∀ z, F.symm (x+z) - F.symm x = F.symm (y+z) - F.symm y)
    (x y : Coeff) (he : π x = π y) (s : ℝ) :
    graph H x s - x = graph H y s - y := by
  let z := graph H x s - x
  have ht (n : ℕ) : π (F.symm^[n] x) = π (F.symm^[n] y) := by
    induction n with
    | zero => exact he
    | succ n ih => simp only [Function.iterate_succ_apply']; exact hπ _ _ ih
  have hh (n : ℕ) : F.symm^[n] (x+z) - F.symm^[n] x = F.symm^[n] (y+z) - F.symm^[n] y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hd _ _ (ht n) (F.symm^[n] (x+z) - F.symm^[n] x)
      rw [add_sub_cancel (F.symm^[n] x) _,ih,add_sub_cancel (F.symm^[n] y) _] at h
      simp only [Function.iterate_succ_apply']
      exact h
  have hm (n : ℕ) : ρ^n * ‖F.symm^[n] (y+z) - F.symm^[n] y‖ ≤ |s| := by
    rw [← hh,show x+z = graph H x s from add_sub_cancel _ _]
    exact graph_bound H x s n
  have hu := graph_unique H hm
  have hv : z 2 = s := by simp [z,graph_height]
  rw [Pi.add_apply,hv,add_sub_cancel_left] at hu
  rw [← hu,add_sub_cancel_left]

end
end LedrappierYoung.StrongArc.Cone.Backward
