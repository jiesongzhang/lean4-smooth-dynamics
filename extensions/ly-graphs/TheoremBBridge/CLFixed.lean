import TheoremBBridge.SlopeWindowFixed

/-!
# A two-sided weighted fixed point for center curves

The level indexed by `n : ℤ` is rescaled by `ρ ^ n.natAbs`, with `ρ < 1`.
The first coordinate is read from the preceding level, the last from the
following level. The middle one is prescribed at zero and propagated away
from zero. The diagonal model is inverted only in the latter two rows.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

abbrev Seq := ℤ →ᵇ Coeff

/-- Ratio of the weight at n to the weight at n+1. -/
def ratio (ρ : ℝ) (n : ℤ) : ℝ := if n < 0 then ρ else ρ⁻¹

variable {r : Fin 3 → ℝ} {ρ δ K s t : ℝ} {B : ℤ → Coeff → Coeff}

structure Gap (r : Fin 3 → ℝ) (ρ δ K : ℝ) : Prop where
  rate : 0 < ρ
  shrink : ρ < 1
  error : 0 < δ
  pos : 0 ≤ K
  small : K < 1
  center : |r 1| = 1
  first : |r 0| + δ ≤ K * ρ
  mid : ρ + δ ≤ K
  last : ρ⁻¹ + δ ≤ K * |r 2|

structure Rows (B : ℤ → Coeff → Coeff) (r : Fin 3 → ℝ) (δ : ℝ) : Prop where
  zero : ∀ n, B n 0 = 0
  error : ∀ n v w i, |B n v i - B n w i - r i * (v i - w i)| ≤ δ * ‖v-w‖

theorem ratio_pos (h : 0 < ρ) (n : ℤ) : 0 < ratio ρ n := by
  unfold ratio
  split <;> positivity

theorem ratio_lower (h : 0 < ρ) (h' : ρ < 1) (n : ℤ) : ρ ≤ ratio ρ n := by
  unfold ratio
  split
  · exact le_rfl
  exact h'.le.trans ((one_le_inv₀ h).mpr h'.le)

theorem ratio_upper (h : 0 < ρ) (h' : ρ < 1) (n : ℤ) : ratio ρ n ≤ ρ⁻¹ := by
  unfold ratio
  split
  · exact h'.le.trans ((one_le_inv₀ h).mpr h'.le)
  exact le_rfl

theorem Gap.forward (G : Gap r ρ δ K) {n : ℤ} {i : Fin 3}
    (h : i = 0 ∨ i = 1 ∧ 0 < n) : |r i| + δ ≤ K * ratio ρ (n-1) := by
  rcases h with rfl | ⟨rfl,hn⟩
  · exact G.first.trans (mul_le_mul_of_nonneg_left (ratio_lower G.rate G.shrink _) G.pos)
  rw [G.center,ratio,ite_eq_right (by omega),← div_eq_mul_inv,le_div_iff₀ G.rate]
  exact le_trans (by nlinarith [G.shrink,G.error] : (1+δ)*ρ ≤ ρ+δ) G.mid

theorem Gap.backward (G : Gap r ρ δ K) {n : ℤ} {i : Fin 3}
    (h : i = 2 ∨ i = 1 ∧ n < 0) : ratio ρ n + δ ≤ K * |r i| := by
  rcases h with rfl | ⟨rfl,hn⟩
  · exact (add_le_add_left (ratio_upper G.rate G.shrink n) _).trans G.last
  rw [G.center,mul_one,ratio,ite_eq_left hn]
  exact G.mid

theorem Gap.nonzero (G : Gap r ρ δ K) {n : ℤ} {i : Fin 3}
    (h : i = 2 ∨ i = 1 ∧ n < 0) : 0 < |r i| :=
  pos_of_mul_pos_right ((add_pos (ratio_pos G.rate n) G.error).trans_le (G.backward h)) G.pos

theorem Rows.lip (H : Rows B r δ) (n : ℤ) (v w : Coeff) (i : Fin 3) :
    |B n v i - B n w i| ≤ (|r i| + δ) * ‖v-w‖ := by
  have he := abs_sub_le (B n v i) (B n w i + r i * (v i - w i)) (B n w i)
  rw [← sub_sub,add_sub_cancel_left,abs_mul] at he
  rw [add_mul,add_comm]
  exact he.trans (add_le_add (H.error _ _ _ _)
    (mul_le_mul_of_nonneg_left (coeff_le (v-w) i) (abs_nonneg _)))

def step (B : ℤ → Coeff → Coeff) (r : Fin 3 → ℝ) (ρ s : ℝ)
    (v : ℤ → Coeff) (n : ℤ) (i : Fin 3) : ℝ :=
  if i = 1 ∧ n = 0 then s
  else if i = 0 ∨ i = 1 ∧ 0 < n then B (n-1) (v (n-1)) i / ratio ρ (n-1)
  else (ratio ρ n * v (n+1) i - (B n (v n) i - r i * v n i)) / r i

variable (G : Gap r ρ δ K) (H : Rows B r δ)
include G H

set_option maxHeartbeats 600000 in
theorem step_bound {v w : ℤ → Coeff} {d : ℝ}
    (hd : ∀ n, ‖v n - w n‖ ≤ d) (n : ℤ) :
    ‖step B r ρ s v n - step B r ρ t w n‖ ≤ max |s-t| (K*d) := by
  have hd' := (norm_nonneg _).trans (hd n)
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))).mpr ?_
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,step,step]
  split
  · exact le_max_left _ _
  apply le_max_of_le_right
  split
  · rename_i hi
    have hp := ratio_pos G.rate (n-1)
    rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (H.lip _ _ _ _).trans ((mul_le_mul (G.forward hi) (hd _)
      (norm_nonneg _) (mul_nonneg G.pos hp.le)).trans_eq (by ring))
  rename_i h0 h1
  have hi : i = 2 ∨ i = 1 ∧ n < 0 := by omega
  have hp := ratio_pos G.rate n
  rw [← sub_div,abs_div,div_le_iff₀ (G.nonzero hi),sub_sub_sub_comm,← mul_sub,
    sub_sub_sub_comm (B n (v n) i),← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos hp]
  have e := (H.error n (v n) (w n) i).trans (mul_le_mul_of_nonneg_left (hd n) G.error.le)
  have h : |v (n+1) i - w (n+1) i| ≤ d := (coeff_le _ i).trans (hd (n+1))
  refine (add_le_add (mul_le_mul_of_nonneg_left h hp.le) e).trans ?_
  rw [← add_mul,mul_right_comm K]
  exact mul_le_mul_of_nonneg_right (G.backward hi) hd'

theorem step_norm (s : ℝ) (v : Seq) (n : ℤ) :
    ‖step B r ρ s v n‖ ≤ max |s| (K * ‖v‖) := by
  have h := step_bound G H (s := s) (t := 0) (v := v) (w := fun _ => 0) (d := ‖v‖)
    (fun i => by rw [sub_zero]; exact v.norm_coe_le_norm i) n
  have he : step B r ρ 0 (fun _ => 0) n = 0 := by
    ext i
    simp [step,H.zero]
  rwa [he,sub_zero,sub_zero] at h

def update (G : Gap r ρ δ K) (H : Rows B r δ) (s : ℝ) (v : Seq) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete _ _ (step_norm G H s v)

theorem contracting (s : ℝ) :
    ContractingWith (⟨K,G.pos⟩ : ℝ≥0) (update G H s) := by
  refine ⟨G.small,LipschitzWith.of_dist_le_mul ?_⟩
  intro v w
  change dist (update G H s v) (update G H s w) ≤ K * dist v w
  rw [dist_eq_norm,dist_eq_norm]
  have h := mul_nonneg G.pos (norm_nonneg (v-w))
  refine (BoundedContinuousFunction.norm_le h).mpr ?_
  intro n
  have hh := step_bound G H (s := s) (t := s) (v := v) (w := w)
    (fun i => (v-w).norm_coe_le_norm i) n
  rw [sub_self,abs_zero,max_eq_right h] at hh
  exact hh

def orbit (G : Gap r ρ δ K) (H : Rows B r δ) (s : ℝ) : Seq :=
  (contracting G H s).fixedPoint (update G H s)

theorem orbit_eq (s : ℝ) (n : ℤ) :
    step B r ρ s (orbit G H s) n = orbit G H s n :=
  congrArg (fun u : Seq => u n) ((contracting G H s).fixedPoint_isFixedPt).eq

end
end LedrappierYoung.StrongArc.Cone.Center
