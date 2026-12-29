import LedrappierYoung.ChartMidpoint

/-!
# A finite chart segment with a neutral band

The dichotomy in `ChartMidpoint` allows small expansion in the
fast and middle components. If the chord exceeds that bound, it must
expand faster along the slow component for every remaining step.
The terminal error therefore decays exponentially in the window length.
-/

namespace LedrappierYoung.MovingChart

private theorem segment_bound {d : ℕ → ℝ} {s γ : ℝ} {n m : ℕ}
    (hs : γ < s) (hm : m ≤ n) (hd : ∀ i, 0 ≤ d i)
    (hw : ∀ i : ℕ, 1 ≤ i → i+1 ≤ n →
      d i ≤ Real.exp γ * d (i-1) ∨ d i ≤ Real.exp (-s) * d (i+1)) :
    d m ≤ scale γ m * d 0 + scale s m * scale (-s) n * d n := by
  have strong (i : ℕ) (hi : 1 ≤ i) (hin : i+1 ≤ n)
      (h : Real.exp γ * d (i-1) < d i) :
      Real.exp γ * d i < d (i+1) := by
    have h' := (hw i hi hin).resolve_left h.not_ge
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)] at h'
    exact (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hs)
      ((mul_nonneg (Real.exp_pos _).le (hd _)).trans_lt h)).trans_le h'
  have rise (i : ℕ) : i ≤ n → scale γ i * d 0 < d i → Real.exp γ * d (i-1) < d i := by
    induction i with
    | zero => simp [scale]
    | succ i ih =>
      intro hi h
      by_cases hbad : scale γ i * d 0 < d i
      · have hpos : 1 ≤ i := by
          by_contra! hlt
          simp [show i = 0 by omega, scale] at hbad
        exact strong i hpos hi (ih (by omega) hbad)
      · refine (mul_le_mul_of_nonneg_left (not_lt.mp hbad) (Real.exp_pos _).le).trans_lt ?_
        rw [scale, Nat.cast_succ, add_mul, one_mul, add_comm _ γ, Real.exp_add, mul_assoc] at h
        exact h
  have far (i : ℕ) (hi : m ≤ i) : i ≤ n → scale γ m * d 0 < d m →
      scale γ i * d 0 < d i ∧ d m ≤ scale s m * scale (-s) i * d i := by
    induction i, hi using Nat.le_induction with
    | base =>
      intro _ h
      exact ⟨h, by simp [scale, ← Real.exp_add]⟩
    | succ i _ ih =>
      intro hi h
      obtain ⟨hbad, hbound⟩ := ih (by omega) h
      have hp : 1 ≤ i := by
        by_contra! hlt
        simp [show i = 0 by omega, scale] at hbad
      have hr := rise i (by omega) hbad
      have hg := strong i hp hi hr
      constructor
      · rw [scale, Nat.cast_succ, add_mul, one_mul, add_comm _ γ, Real.exp_add, mul_assoc]
        exact (mul_lt_mul_of_pos_left hbad (Real.exp_pos _)).trans hg
      have hstep := (hw i hp hi).resolve_left hr.not_ge
      refine hbound.trans ((mul_le_mul_of_nonneg_left hstep
        (mul_nonneg (scale_pos _ _).le (scale_pos _ _).le)).trans_eq ?_)
      rw [scale, scale, scale, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
      ring
  rcases le_or_gt (d m) (scale γ m * d 0) with h | h
  · exact le_add_of_le_of_nonneg h
      (mul_nonneg (mul_nonneg (scale_pos _ _).le (scale_pos _ _).le) (hd _))
  exact le_add_of_nonneg_of_le (mul_nonneg (scale_pos _ _).le (hd _)) (far n hm le_rfl h).2

variable {X S W U : Type} [MetricSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ W] [NormedSpace ℝ U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace U]
    {G : MovingChart X S W U} {T : X ≃ X} {Y : Set X} {pairs : X → X → Prop}
    {τ a b g θ B η r κ R : ℝ} {C : X → ℝ}

theorem Atlas.neutral_segment (H : G.Atlas T Y pairs g θ B C)
    (P : G.Estimates Y τ a b g η r κ R) (hK : ∀ x n, G.K x n = Metric.closedBall 0 4)
    {s γ : ℝ} (hs : γ < s) (h1 : -γ ≤ a + η) (h2 : τ - η ≤ -s)
    {z : X} (hz : z ∈ Y) (x y : X) {m n : ℕ} (hmn : m ≤ n)
    (hx : ∀ i : ℕ, i ≤ n → T.symm^[i] x ∈ G.domain z i)
    (hy : ∀ i : ℕ, i ≤ n → T.symm^[i] y ∈ G.domain z i) :
    dist (T.symm^[m] x) (T.symm^[m] y) ≤
      B * (C z + 8) * scale (θ + γ) m * dist x y +
      B * (C z + 8) * scale (θ + s) m * scale (-s) n := by
  let u := G.path T z x
  let v := G.path T z y
  let d (i : ℕ) := dist (u i) (v i)
  have hu (i : ℕ) (hi : i ≤ n) : u i ∈ G.K z i := H.image z hz i (hx i hi)
  have hv (i : ℕ) (hi : i ≤ n) : v i ∈ G.K z i := H.image z hz i (hy i hi)
  have hu' (i : ℕ) (hi : i + 1 ≤ n) : G.F z i (u i) = u (i + 1) :=
    (H.transition z hz i _ (hx i (by omega)) _ (hx _ hi)).mpr
      (Function.iterate_succ_apply' T.symm i x).symm
  have hv' (i : ℕ) (hi : i + 1 ≤ n) : G.F z i (v i) = v (i + 1) :=
    (H.transition z hz i _ (hy i (by omega)) _ (hy _ hi)).mpr
      (Function.iterate_succ_apply' T.symm i y).symm
  have hsr : -γ ≤ r := h1.trans (P.middle_gap.trans (P.fast_gap.trans P.weight.fast).le)
  have hw (i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 ≤ n) :
      d i ≤ Real.exp γ * d (i - 1) ∨ d i ≤ Real.exp (-s) * d (i + 1) := by
    by_cases hslow : d i ≤ dist (u i).2.2 (v i).2.2
    · have h := (P.step z hz i).slow _ (hu i (by omega)) _ (hv i (by omega)) hslow
      rw [hu' i hi', hv' i hi'] at h
      have hnext : dist (u (i + 1)).2.2 (v (i + 1)).2.2 ≤ d (i + 1) := by
        unfold d
        rw [Prod.dist_eq, Prod.dist_eq]
        exact le_max_of_le_right (le_max_right _ _)
      right
      exact hslow.trans (h.trans (mul_le_mul (Real.exp_le_exp.mpr h2)
        hnext dist_nonneg (Real.exp_pos _).le))
    · have hprev : i - 1 + 1 ≤ n := by omega
      have hf := (P.step z hz (i - 1)).fast _ (hu _ (by omega)) _ (hv _ (by omega))
      have hm := (P.step z hz (i - 1)).middle _ (hu _ (by omega)) _ (hv _ (by omega))
      rw [hu' _ hprev, hv' _ hprev, Nat.sub_add_cancel hi] at hf hm
      have hbound : d i ≤ max (dist (u i).1 (v i).1) (dist (u i).2.1 (v i).2.1) := by
        have he : d i = max (max (dist (u i).1 (v i).1) (dist (u i).2.1 (v i).2.1))
            (dist (u i).2.2 (v i).2.2) := by
          unfold d
          rw [Prod.dist_eq, Prod.dist_eq, max_assoc]
        exact (max_choice _ _).elim (fun h => (he.trans h).le)
          (fun h => (hslow (he.trans h).le).elim)
      left
      exact hbound.trans (max_le
        (hf.trans (mul_le_mul (Real.exp_le_exp.mpr (by simpa only [neg_neg] using neg_le_neg hsr : -r ≤ γ))
          le_rfl dist_nonneg (Real.exp_pos _).le))
        (hm.trans (mul_le_mul (Real.exp_le_exp.mpr (by simpa only [neg_neg] using neg_le_neg h1 : -(a + η) ≤ γ))
          le_rfl dist_nonneg (Real.exp_pos _).le)))
  have hB := zero_le_one.trans H.size
  have hC := hB.trans (H.distortion z)
  have hstart : d 0 ≤ (C z + 8) * dist x y := by
    have he : d 0 ≤ C z * scale θ 0 * dist x y :=
      H.read_bound z hz 0 _ (hx 0 (by omega)) _ (hy 0 (by omega))
    rw [show scale θ 0 = 1 by simp [scale], mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) dist_nonneg)
  have hend : d n ≤ C z + 8 := by
    have hup := hu n le_rfl
    have hvp := hv n le_rfl
    rw [hK, Metric.mem_closedBall, dist_zero_right] at hup hvp
    exact (dist_le_norm_add_norm _ _).trans (by linarith only [hup,hvp,hC])
  have hseg := (segment_bound hs hmn (fun _ => dist_nonneg) hw).trans (add_le_add
    (mul_le_mul_of_nonneg_left hstart (scale_pos _ _).le)
    (mul_le_mul_of_nonneg_left hend (mul_nonneg (scale_pos _ _).le (scale_pos _ _).le)))
  refine (H.inverse_bound z hz m _ (hx _ hmn) _ (hy _ hmn)).trans
    ((mul_le_mul_of_nonneg_left hseg (mul_nonneg hB (scale_pos _ _).le)).trans_eq ?_)
  simp only [scale, mul_add (m:ℝ), Real.exp_add]
  ring

end LedrappierYoung.MovingChart
