import LedrappierYoung.ChartMidpoint

/-!
# Finite three-band cone estimate

At the midpoint the whole chord is controlled by the centre coordinate,
or one of its extreme components forces exponential growth up to the
corresponding endpoint of the segment.
-/

namespace LedrappierYoung.MovingChart

private theorem cone_bound {d f w v : ℕ → ℝ} {l : ℕ} {r b a t s : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (ht : t ≤ -s) (ha : -s < a) (hb : b < r)
    (hmax : ∀ i, d i = max (f i) (max (w i) (v i)))
    (hd : ∀ i, 0 ≤ d i) (hw₀ : 0 ≤ w l)
    (hf : ∀ i < 2 * l, f (i+1) ≤ Real.exp (-r) * d i)
    (hw : ∀ i < 2 * l, w (i+1) ≤ Real.exp (-a) * d i)
    (hl : ∀ i < 2 * l, d i ≤ w i → w i ≤ Real.exp b * w (i+1))
    (hv : ∀ i < 2 * l, d i ≤ v i → v i ≤ Real.exp t * v (i+1)) :
    d l ≤ w l + scale (-s) l * max (d 0) (d (2 * l)) := by
  have cases' (i : ℕ) : d i ≤ f i ∨ d i ≤ w i ∨ d i ≤ v i := by
    rw [← le_max_iff, ← le_max_iff, ← hmax]
  have mid (i : ℕ) : w i ≤ d i := by
    rw [hmax]
    exact le_max_of_le_right (le_max_left _ _)
  have slow (i : ℕ) : v i ≤ d i := by
    rw [hmax]
    exact le_max_of_le_right (le_max_right _ _)
  have hfast (i : ℕ) (hi : i ≤ 2 * l) (h : d i ≤ f i) :
      d i ≤ scale (-s) i * d 0 := by
    induction i with
    | zero => simp [scale]
    | succ i ih =>
      rcases (hd i).eq_or_lt with hzero | hpos
      · exact (h.trans (hf i hi)).trans (by
          rw [← hzero, mul_zero]
          exact mul_nonneg (scale_pos _ _).le (hd _))
      have hu := h.trans (hf i hi)
      have hp : d i ≤ f i := by
        by_contra hn
        have hbound (c : ℝ) (hc : c < r) (hh : d i ≤ Real.exp c * d (i+1)) : False := by
          have hh' := hh.trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
          rw [← mul_assoc, ← Real.exp_add] at hh'
          exact (mul_lt_of_lt_one_left hpos
            (Real.exp_lt_one_iff.mpr (by linarith only [hc]))).not_ge hh'
        rcases (cases' i).resolve_left hn with he | he
        · exact hbound b hb (he.trans ((hl i hi he).trans
            (mul_le_mul_of_nonneg_left (mid _) (Real.exp_pos _).le)))
        exact hbound t (by linarith only [ht, hs, hsr]) (he.trans ((hv i hi he).trans
          (mul_le_mul_of_nonneg_left (slow _) (Real.exp_pos _).le)))
      rw [scale, Nat.cast_succ, add_mul, one_mul, add_comm _ (-s), Real.exp_add, mul_assoc]
      exact hu.trans (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hsr))
        (ih (by omega) hp) (hd _) (Real.exp_pos _).le)
  have hslow (i j : ℕ) (hij : i + j ≤ 2 * l) (h : d i ≤ v i) :
      d i ≤ scale (-s) j * d (i+j) := by
    induction j generalizing i with
    | zero => simp [scale]
    | succ j ih =>
      rcases (hd i).eq_or_lt with hzero | hpos
      · rw [← hzero]
        exact mul_nonneg (scale_pos _ _).le (hd _)
      have hi : i < 2 * l := by omega
      have hu := h.trans ((hv i hi h).trans
        (mul_le_mul_of_nonneg_left (slow _) (Real.exp_pos _).le))
      have hp : d (i+1) ≤ v (i+1) := by
        by_contra hn
        have hbound (c : ℝ) (hc : t < c) (hh : d (i+1) ≤ Real.exp (-c) * d i) : False := by
          have hh' := hu.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
          rw [← mul_assoc, ← Real.exp_add] at hh'
          exact (mul_lt_of_lt_one_left hpos
            (Real.exp_lt_one_iff.mpr (by linarith only [hc]))).not_ge hh'
        rcases (cases' (i+1)) with he | he | he
        · exact hbound r (by linarith only [ht, hs, hsr]) (he.trans (hf i hi))
        · exact hbound a (ht.trans_lt ha) (he.trans (hw i hi))
        exact hn he
      rw [scale, Nat.cast_succ, add_mul, one_mul, add_comm _ (-s), Real.exp_add, mul_assoc,
        show i + (j+1) = i+1+j by omega]
      exact hu.trans (mul_le_mul (Real.exp_le_exp.mpr ht) (ih (i+1) (by omega) hp)
        (hd _) (Real.exp_pos _).le)
  rcases cases' l with h | h | h
  · exact le_add_of_nonneg_of_le hw₀ ((hfast l (by omega) h).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (scale_pos _ _).le))
  · exact (le_add_of_le_of_nonneg h
      (mul_nonneg (scale_pos _ _).le (le_max_of_le_left (hd _))))
  have he := hslow l l (by omega) h
  rw [← two_mul] at he
  exact le_add_of_nonneg_of_le hw₀ (he.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (scale_pos _ _).le))

variable {X S W U : Type} [MetricSpace X]
    [NormedAddCommGroup S] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ W] [NormedSpace ℝ U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace U]
    {G : MovingChart X S W U} {T : X ≃ X} {Y : Set X} {pairs : X → X → Prop}
    {τ a b g θ B η r κ R : ℝ} {C : X → ℝ}

/-- The two comparison points only have to stay in the reference charts
on the finite segment. The loss is one inverse chart distortion at time
`l` and at most two units of chart distortion at the endpoints. -/
theorem Atlas.center_midpoint (H : G.Atlas T Y pairs g θ B C)
    (P : G.Estimates Y τ a b g η r κ R)
    {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (h1 : -s < a + η) (h2 : τ - η ≤ -s) (hθ : 0 ≤ θ)
    {z : X} (hz : z ∈ Y) (x y : X) (l : ℕ)
    (hx : ∀ i : ℕ, i ≤ 2 * l → T.symm^[i] x ∈ G.domain z i)
    (hy : ∀ i : ℕ, i ≤ 2 * l → T.symm^[i] y ∈ G.domain z i) :
    dist (T.symm^[l] x) (T.symm^[l] y) ≤
      B * scale θ l * dist (G.read z l (T.symm^[l] x)).2.1 (G.read z l (T.symm^[l] y)).2.1 +
      (B * C z) * scale (3 * θ - s) l *
      max (dist x y) (dist (T.symm^[2 * l] x) (T.symm^[2 * l] y)) := by
  let u := G.path T z x
  let v := G.path T z y
  let d (i : ℕ) := dist (u i) (v i)
  have hu (i : ℕ) (hi : i ≤ 2 * l) : u i ∈ G.K z i := H.image z hz i (hx i hi)
  have hv (i : ℕ) (hi : i ≤ 2 * l) : v i ∈ G.K z i := H.image z hz i (hy i hi)
  have hu' (i : ℕ) (hi : i + 1 ≤ 2 * l) : G.F z i (u i) = u (i + 1) :=
    (H.transition z hz i _ (hx i (by omega)) _ (hx _ hi)).mpr
      (Function.iterate_succ_apply' T.symm i x).symm
  have hv' (i : ℕ) (hi : i + 1 ≤ 2 * l) : G.F z i (v i) = v (i + 1) :=
    (H.transition z hz i _ (hy i (by omega)) _ (hy _ hi)).mpr
      (Function.iterate_succ_apply' T.symm i y).symm
  let w := fun i => dist (u i).2.1 (v i).2.1
  have hm : d l ≤ w l + scale (-s) l * max (d 0) (d (2*l)) := by
    refine cone_bound (f := fun i => dist (u i).1 (v i).1) (w := w)
      (v := fun i => dist (u i).2.2 (v i).2.2) hs hsr h2 h1 (P.fast_gap.trans P.weight.fast)
      (fun i => ?_) (fun i => dist_nonneg) dist_nonneg ?_ ?_ ?_ ?_
    · unfold d w
      rw [Prod.dist_eq, Prod.dist_eq]
    · intro i hi
      have h := (P.step z hz i).fast _ (hu i hi.le) _ (hv i hi.le)
      rw [hu' i hi, hv' i hi] at h
      exact h
    · intro i hi
      have h := (P.step z hz i).middle _ (hu i hi.le) _ (hv i hi.le)
      rw [hu' i hi, hv' i hi] at h
      exact h
    · intro i hi hw
      have h := (P.step z hz i).lower _ (hu i hi.le) _ (hv i hi.le) hw
      rw [hu' i hi, hv' i hi] at h
      exact h
    · intro i hi hw
      have h := (P.step z hz i).slow _ (hu i hi.le) _ (hv i hi.le) hw
      rw [hu' i hi, hv' i hi] at h
      exact h
  let D := max (dist x y) (dist (T.symm^[2 * l] x) (T.symm^[2 * l] y))
  have hB := zero_le_one.trans H.size
  have hC := hB.trans (H.distortion z)
  have hbound : max (d 0) (d (2 * l)) ≤ C z * scale θ (2 * l) * D := by
    apply max_le
    · have h : d 0 ≤ C z * scale θ 0 * dist x y :=
        H.read_bound z hz 0 _ (hx 0 (by omega)) _ (hy 0 (by omega))
      have hθ' : scale θ 0 ≤ scale θ (2 * l) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.zero_le _)) hθ)
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hθ' hC)
        (le_max_left _ _) dist_nonneg (mul_nonneg hC (scale_pos _ _).le))
    · exact (H.read_bound z hz _ _ (hx _ le_rfl) _ (hy _ le_rfl)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hC (scale_pos _ _).le))
  have hmid := hm.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hbound (scale_pos _ _).le))
  refine (H.inverse_bound z hz l _ (hx _ (by omega)) _ (hy _ (by omega))).trans
    ((mul_le_mul_of_nonneg_left hmid (mul_nonneg hB (scale_pos _ _).le)).trans_eq ?_)
  have he : scale θ l * scale (-s) l * scale θ (2 * l) = scale (3 * θ - s) l := by
    simp only [scale, ← Real.exp_add, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  rw [← he]
  change B * scale θ l * (w l + scale (-s) l * (C z * scale θ (2 * l) * D)) =
    B * scale θ l * w l + B * C z * (scale θ l * scale (-s) l * scale θ (2 * l)) * D
  ring

end LedrappierYoung.MovingChart
