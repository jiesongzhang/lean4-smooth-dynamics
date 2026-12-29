import TheoremBBridge.SlopeWindowFixed

/-!
# The differentiated graph transform for the central direction

The speed along the center is fixed by the invariant line before we
differentiate any approximation. Pulling a curve back multiplies its
speed by the reciprocal of the pivot at its predecessor. The two
derivative coordinates evolve with different time directions.
-/

open Set Filter Metric
open scoped Topology NNReal

namespace LedrappierYoung.StrongArc.Cone.CenterJet

noncomputable section

variable {X : Type} {f : X ≃ X} {r : Fin 3 → ℝ} {δ γ : ℝ}
    {D : X → Coeff →L[ℝ] Coeff} {J : X → Coeff → Coeff}
    {m : X → ℝ} {q v w : X → Coeff}

def jetRow (D : X → Coeff →L[ℝ] Coeff) (J : X → Coeff → Coeff)
    (r : Fin 3 → ℝ) (q v : X → Coeff) (x : X) (i : Fin 3) : ℝ :=
  J x (q x) i + rowError D r x (v x) i

def jetCorr (f : X ≃ X) (D : X → Coeff →L[ℝ] Coeff) (J : X → Coeff → Coeff)
    (r : Fin 3 → ℝ) (m : X → ℝ) (q v : X → Coeff) (x : X) (i : Fin 3) : ℝ :=
  jetRow D J r q v x i - (jetRow D J r q v x 1 * q (f x) i +
    rowError D r x (q x) 1 * (m x * v (f x) i))

def jet (f : X ≃ X) (D : X → Coeff →L[ℝ] Coeff) (J : X → Coeff → Coeff)
    (r : Fin 3 → ℝ) (m : X → ℝ) (q v : X → Coeff) (x : X) (i : Fin 3) : ℝ :=
  if i < 1 then (r i * v (f.symm x) i + jetCorr f D J r m q v (f.symm x) i) / m (f.symm x)
  else if 1 < i then (m x * v (f x) i - jetCorr f D J r m q v x i) / r i
  else 0

/-- The two gaps used in the derivative contraction. -/
structure Window (r : Fin 3 → ℝ) (δ : ℝ) (m : X → ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  lt : K < 1
  nz : ∀ x, m x ≠ 0
  two : ∀ x, |m x| ≤ 2
  slow : ∀ x, |r 0| + 4*δ ≤ K * |m x|
  fast : ∀ x, |m x| + 4*δ ≤ K * |r 2|

variable {K : ℝ}

theorem jetCorr_lip (H : Narrow D r δ γ) (W : Window r δ m K) (hq : ∀ x, ‖q x‖ ≤ 1)
    {d : ℝ} (hd : ∀ x, ‖v x - w x‖ ≤ d) (f : X ≃ X) (J : X → Coeff → Coeff)
    (x : X) (i : Fin 3) :
    |jetCorr f D J r m q v x i - jetCorr f D J r m q w x i| ≤ 4*δ*d := by
  have he (l : Fin 3) : |jetRow D J r q v x l - jetRow D J r q w x l| ≤ δ*d := by
    rw [jetRow,jetRow,add_sub_add_left_eq_sub]
    exact H.error_le _ _ _ _ (hd x)
  have ha : |(jetRow D J r q v x 1 - jetRow D J r q w x 1) * q (f x) i| ≤ δ*d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((coeff_le _ _).trans (hq _))).trans (he 1)
  have hb : |rowError D r x (q x) 1 * (m x * (v (f x) i - w (f x) i))| ≤ δ*(2*d) := by
    rw [abs_mul,abs_mul]
    have hr : |rowError D r x (q x) 1| ≤ δ :=
      (H.rows x _ _).trans (mul_le_of_le_one_right H.error.le (hq x))
    exact mul_le_mul hr (mul_le_mul (W.two _) ((coeff_le _ _).trans (hd _))
      (abs_nonneg _) zero_le_two) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) H.error.le
  unfold jetCorr
  rw [sub_sub_sub_comm,add_sub_add_comm,← sub_mul,← mul_sub,← mul_sub]
  exact (abs_sub _ _).trans ((add_le_add (he i) ((abs_add_le _ _).trans
    (add_le_add ha hb))).trans_eq (by ring))

theorem jet_lip (H : Narrow D r δ γ) (W : Window r δ m K) (hq : ∀ x, ‖q x‖ ≤ 1)
    {d : ℝ} (hd : ∀ x, ‖v x - w x‖ ≤ d) (f : X ≃ X) (J : X → Coeff → Coeff)
    (x : X) : ‖jet f D J r m q v x - jet f D J r m q w x‖ ≤ K*d := by
  have h := (norm_nonneg _).trans (hd x)
  have hn : 0 ≤ K*d := mul_nonneg W.pos h
  have hu (y i) : |v y i - w y i| ≤ d := (coeff_le _ _).trans (hd y)
  have hc := jetCorr_lip H W hq hd f J
  refine (pi_norm_le_iff_of_nonneg hn).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs,jet,jet]
  fin_cases i
  · simp only [Fin.zero_eta,Fin.zero_lt_one,↓reduceIte]
    rw [← sub_div,abs_div,div_le_iff₀ (abs_pos.mpr (W.nz _)),add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hu _ _) (abs_nonneg _)) (hc _ _)).trans ?_
    rw [← add_mul,mul_right_comm K]
    exact mul_le_mul_of_nonneg_right (W.slow _) h
  · simpa using hn
  · change |(m x * v (f x) 2 - jetCorr f D J r m q v x 2) / r 2 -
        (m x * w (f x) 2 - jetCorr f D J r m q w x 2) / r 2| ≤ K*d
    rw [← sub_div,abs_div,div_le_iff₀ (abs_pos.mpr (H.nonzero (show (1:Fin 3)<2 by decide))),
      sub_sub_sub_comm,← mul_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hu _ _) (abs_nonneg _)) (hc _ _)).trans ?_
    rw [← add_mul,mul_right_comm K]
    exact mul_le_mul_of_nonneg_right (W.fast _) h

variable [TopologicalSpace X] {p : X → Coeff}

theorem window (H : Narrow D r δ γ) (P : Line f D 1 p)
    (hc : r 1 = 1) (hδ : 5*δ < γ) :
    ∃ K : ℝ, Window r δ (fun x => D x (p x) 1) K := by
  have hs := H.gap 0 1 (by decide)
  have hf := H.gap 1 2 (by decide)
  rw [hc,abs_one] at hs hf
  have hd : 0 < 1-δ := by linarith [H.error,abs_nonneg (r 0)]
  have hf' := abs_pos.mpr (H.nonzero (show (1:Fin 3)<2 by decide))
  let A := (|r 0| + 4*δ) / (1-δ)
  let B := (1 + 5*δ) / |r 2|
  have hA : A < 1 := by
    unfold A
    rw [div_lt_iff₀ hd]
    linarith
  have hB : B < 1 := by
    unfold B
    rw [div_lt_iff₀ hf']
    linarith
  have hk : 0 ≤ max A B :=
    le_max_of_le_left (div_nonneg (add_nonneg (abs_nonneg _)
      (mul_nonneg (by norm_num) H.error.le)) hd.le)
  have hm (x) : 1-δ ≤ |D x (p x) 1| ∧ |D x (p x) 1| ≤ 1+δ := by
    have he := abs_delta (H.pivot P x)
    rw [hc,abs_one,abs_le] at he
    constructor <;> linarith
  refine ⟨max A B, hk,max_lt hA hB,
    fun x => abs_pos.mp (hd.trans_le (hm x).1),fun x => ?_,fun x => ?_,fun x => ?_⟩
  · linarith [(hm x).2]
  · exact ((div_le_iff₀ hd).mp (le_max_left A B)).trans
      (mul_le_mul_of_nonneg_left (hm _).1 hk)
  · exact (show |D x (p x) 1| + 4*δ ≤ 1 + 5*δ by linarith only [(hm x).2]).trans
      ((div_le_iff₀ hf').mp (le_max_right A B))

end
end LedrappierYoung.StrongArc.Cone.CenterJet
