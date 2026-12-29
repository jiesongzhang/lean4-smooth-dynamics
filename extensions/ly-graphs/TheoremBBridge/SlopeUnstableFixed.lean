import TheoremBBridge.SlopeWindowFixed

/-!
# A weighted orbit construction of strong leaves

The input at level n acts on rescaled differences at level n+1.
The output is the unique bounded orbit with prescribed last coordinate
at time zero. No differentiability or compactness is needed yet.
-/

open MeasureTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Backward

noncomputable section

abbrev Seq := ℕ →ᵇ Coeff

variable {B : ℕ → Coeff → Coeff} {ρ a K s t : ℝ}

structure Bounds (B : ℕ → Coeff → Coeff) (ρ a K : ℝ) : Prop where
  rate : 1 < ρ
  fast : ρ < |a|
  margin : ρ ≤ K * |a|
  pos : 0 ≤ K
  small : K < 1
  zero : ∀ n, B n 0 = 0
  slow : ∀ n v w i, i ≠ 2 → |B n v i - B n w i| ≤ K * ρ * ‖v-w‖
  error : ∀ n v w,
    |(B n v 2 - a * v 2) - (B n w 2 - a * w 2)| ≤ (K * |a| - ρ) * ‖v-w‖

def fastStep (B : ℕ → Coeff → Coeff) (ρ a s : ℝ) (v : ℕ → Coeff) : ℕ → ℝ
  | 0 => s
  | n+1 => (ρ * v n 2 - (B n (v (n+1)) 2 - a * v (n+1) 2)) / a

def step (B : ℕ → Coeff → Coeff) (ρ a s : ℝ) (v : ℕ → Coeff) (n : ℕ) : Coeff :=
  fun i => if i = 2 then fastStep B ρ a s v n else B n (v (n+1)) i / ρ

variable (H : Bounds B ρ a K)
include H

theorem rho_pos : 0 < ρ := zero_lt_one.trans H.rate

theorem fast_pos : 0 < |a| := (rho_pos H).trans H.fast

theorem step_bound {v w : ℕ → Coeff} {d : ℝ}
    (hd : ∀ n, ‖v n - w n‖ ≤ d) (n : ℕ) :
    ‖step B ρ a s v n - step B ρ a t w n‖ ≤ max |s-t| (K * d) := by
  have hρ := rho_pos H
  have ha := fast_pos H
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))).mpr ?_
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,step,step]
  split
  · cases n with
    | zero => exact le_max_left _ _
    | succ n =>
      apply le_max_of_le_right
      rw [fastStep,fastStep,← sub_div,abs_div,div_le_iff₀ ha,sub_sub_sub_comm,
        ← mul_sub]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_pos hρ]
      have he := H.error n (v (n+1)) (w (n+1))
      have hv : |v n 2 - w n 2| ≤ d := (coeff_le _ _).trans (hd n)
      have hw := hd (n+1)
      have h1 := sub_nonneg.mpr H.margin
      refine (add_le_add (mul_le_mul_of_nonneg_left hv hρ.le)
        (he.trans (mul_le_mul_of_nonneg_left hw h1))).trans_eq (by ring)
  · rename_i hi
    apply le_max_of_le_right
    rw [← sub_div,abs_div,abs_of_pos hρ,div_le_iff₀ hρ]
    exact (H.slow _ _ _ _ hi).trans ((mul_le_mul_of_nonneg_left (hd (n+1))
      (mul_nonneg H.pos hρ.le)).trans_eq (by ring))

theorem step_norm (s : ℝ) (v : Seq) (n : ℕ) :
    ‖step B ρ a s v n‖ ≤ max |s| (K * ‖v‖) := by
  have h := step_bound H (s := s) (t := 0) (v := v) (w := fun _ => 0) (d := ‖v‖)
    (fun i => by rw [sub_zero]; exact v.norm_coe_le_norm i) n
  have he : step B ρ a 0 (fun _ => 0) n = 0 := by
    ext i
    cases n <;> simp [step,fastStep,H.zero]
  rwa [he,sub_zero,sub_zero] at h

def update (H : Bounds B ρ a K) (s : ℝ) (v : Seq) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete _ _ (step_norm H s v)

theorem contracting (s : ℝ) :
    ContractingWith (⟨K,H.pos⟩ : ℝ≥0) (update H s) := by
  refine ⟨H.small,LipschitzWith.of_dist_le_mul ?_⟩
  intro v w
  change dist (update H s v) (update H s w) ≤ K * dist v w
  rw [dist_eq_norm,dist_eq_norm]
  have h := mul_nonneg H.pos (norm_nonneg (v-w))
  refine (BoundedContinuousFunction.norm_le h).mpr ?_
  intro n
  have hh := step_bound H (s := s) (t := s) (v := v) (w := w)
    (fun i => (v-w).norm_coe_le_norm i) n
  rw [sub_self,abs_zero,max_eq_right h] at hh
  exact hh

def orbit (H : Bounds B ρ a K) (s : ℝ) : Seq :=
  (contracting H s).fixedPoint (update H s)

theorem orbit_eq (s : ℝ) (n : ℕ) :
    step B ρ a s (orbit H s) n = orbit H s n :=
  congrArg (fun u : Seq => u n) ((contracting H s).fixedPoint_isFixedPt).eq

end
end LedrappierYoung.StrongArc.Cone.Backward
