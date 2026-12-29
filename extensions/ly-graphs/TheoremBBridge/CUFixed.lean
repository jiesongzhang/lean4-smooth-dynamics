import TheoremBBridge.SlopeUnstableFixed

/-!
# Bounded backward trajectories with two prescribed coordinates

The weight lies strictly between the stable and central moduli. We
prescribe both the central and unstable coordinates at level zero.
The slow coordinate is propagated forwards. Both faster coordinates
are propagated backwards using only the diagonal part as denominator.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.CU

noncomputable section

open Backward (Seq)

variable {B : ℕ → Coeff → Coeff} {r : Fin 3 → ℝ} {ρ K : ℝ} {s t : ℝ × ℝ}

structure Bounds (B : ℕ → Coeff → Coeff) (ρ : ℝ) (r : Fin 3 → ℝ) (K : ℝ) : Prop where
  rate : 0 < ρ
  margin : ∀ i, i ≠ 0 → ρ ≤ K * |r i|
  pos : 0 ≤ K
  small : K < 1
  zero : ∀ n, B n 0 = 0
  slow : ∀ n v w, |B n v 0 - B n w 0| ≤ K * ρ * ‖v-w‖
  error : ∀ n v w i, i ≠ 0 →
    |(B n v i - r i * v i) - (B n w i - r i * w i)| ≤ (K * |r i| - ρ) * ‖v-w‖

/-- Projection to the center and fast coordinates. -/
def axes : Coeff →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj 1).prod (ContinuousLinearMap.proj 2)

theorem axes_apply (v : Coeff) : axes v = (v 1,v 2) := rfl

theorem axes_eq {v : Coeff} (h : axes v = s) (i : Fin 3) (hi : i ≠ 0) :
    v i = if i = 1 then s.1 else s.2 := by
  subst s
  fin_cases i
  · contradiction
  · rfl
  · rfl

def fastStep (B : ℕ → Coeff → Coeff) (ρ : ℝ) (r : Fin 3 → ℝ) (s : ℝ × ℝ)
    (v : ℕ → Coeff) (i : Fin 3) : ℕ → ℝ
  | 0 => if i = 1 then s.1 else s.2
  | n+1 => (ρ * v n i - (B n (v (n+1)) i - r i * v (n+1) i)) / r i

def step (B : ℕ → Coeff → Coeff) (ρ : ℝ) (r : Fin 3 → ℝ) (s : ℝ × ℝ)
    (v : ℕ → Coeff) (n : ℕ) : Coeff :=
  fun i => if i = 0 then B n (v (n+1)) 0 / ρ else fastStep B ρ r s v i n

variable (H : Bounds B ρ r K)
include H

theorem fast_pos (i : Fin 3) (hi : i ≠ 0) : 0 < |r i| := by
  have h := H.rate.trans_le (H.margin i hi)
  exact pos_of_mul_pos_right h H.pos

theorem step_bound {v w : ℕ → Coeff} {d : ℝ}
    (hd : ∀ n, ‖v n - w n‖ ≤ d) (n : ℕ) :
    ‖step B ρ r s v n - step B ρ r t w n‖ ≤ max ‖s-t‖ (K * d) := by
  have hρ := H.rate
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr ?_
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,step,step]
  split
  · apply le_max_of_le_right
    rw [← sub_div,abs_div,abs_of_pos hρ,div_le_iff₀ hρ]
    exact (H.slow _ _ _).trans ((mul_le_mul_of_nonneg_left (hd (n+1))
      (mul_nonneg H.pos hρ.le)).trans_eq (by ring))
  · rename_i hi
    cases n with
    | zero =>
      apply le_max_of_le_left
      simp only [fastStep]
      split
      · exact (Real.norm_eq_abs _).symm.trans_le (norm_fst_le (s-t))
      · exact (Real.norm_eq_abs _).symm.trans_le (norm_snd_le (s-t))
    | succ n =>
      apply le_max_of_le_right
      rw [fastStep,fastStep,← sub_div,abs_div,div_le_iff₀ (fast_pos H i hi),
        sub_sub_sub_comm,← mul_sub]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_pos hρ]
      have he := H.error n (v (n+1)) (w (n+1)) i hi
      have hv : |v n i - w n i| ≤ d := (coeff_le _ _).trans (hd n)
      have h1 := sub_nonneg.mpr (H.margin i hi)
      exact (add_le_add (mul_le_mul_of_nonneg_left hv hρ.le)
        (he.trans (mul_le_mul_of_nonneg_left (hd (n+1)) h1))).trans_eq (by ring)

theorem step_norm (s : ℝ × ℝ) (v : Seq) (n : ℕ) :
    ‖step B ρ r s v n‖ ≤ max ‖s‖ (K * ‖v‖) := by
  have h := step_bound H (s := s) (t := 0) (v := v) (w := fun _ => 0) (d := ‖v‖)
    (fun i => by rw [sub_zero]; exact v.norm_coe_le_norm i) n
  have he : step B ρ r 0 (fun _ => 0) n = 0 := by
    ext i
    cases n <;> simp [step,fastStep,H.zero]
  rwa [he,sub_zero,sub_zero] at h

def update (H : Bounds B ρ r K) (s : ℝ × ℝ) (v : Seq) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete _ _ (step_norm H s v)

theorem contracting (s : ℝ × ℝ) :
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
  rw [sub_self,norm_zero,max_eq_right h] at hh
  exact hh

def orbit (H : Bounds B ρ r K) (s : ℝ × ℝ) : Seq :=
  (contracting H s).fixedPoint (update H s)

theorem orbit_eq (s : ℝ × ℝ) (n : ℕ) :
    step B ρ r s (orbit H s) n = orbit H s n :=
  congrArg (fun u : Seq => u n) ((contracting H s).fixedPoint_isFixedPt).eq

end
end LedrappierYoung.StrongArc.Cone.CU
