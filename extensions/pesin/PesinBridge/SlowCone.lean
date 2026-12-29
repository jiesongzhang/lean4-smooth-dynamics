import PesinBridge.GapCone

/-!
# Endpoint estimates on one affine section

A horizontal cone at any depth propagates to depth zero, where the
section excludes it for distinct points. Thus every difference is
controlled by its slow component along the entire backward segment.
-/

open RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin.GapSequence

variable {du ds : ℕ} {a b K δ l t D : ℝ} (S : GapSequence du ds a b K δ)
  {A : Coord du ds →L[ℝ] Coord du ds} {v p q : Coord du ds}

/-- The slow output satisfies this bound regardless of the input cone. -/
theorem slow_step_bound (hl : Real.exp b + δ ≤ Real.exp l)
    (i : ℤ) (p q : Coord du ds) :
    ‖(S.F i p).2 - (S.F i q).2‖ ≤ Real.exp l * ‖p - q‖ := by
  let L := fderiv ℝ (S.F i) 0
  have hdev : ‖(S.F i p - S.F i q) - L (p - q)‖ ≤ δ * ‖p - q‖ := by
    have h := (S.lip i).norm_sub_le p q
    rw [sub_sub_sub_comm, ← map_sub (fderiv ℝ (S.F i) 0), Real.coe_toNNReal _ S.δ_pos.le] at h
    exact h
  have hsplit : L (p - q) = L (p.1 - q.1, 0) + L (0, p.2 - q.2) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  have hd := (norm_snd_le ((S.F i p - S.F i q) - L (p - q))).trans hdev
  rw [hsplit, Prod.snd_sub, Prod.snd_sub, Prod.snd_add, (S.fast i _).1, zero_add] at hd
  have hs := (S.slow i (p.2 - q.2)).2.trans
    (mul_le_mul_of_nonneg_left (norm_snd_le (p - q)) (Real.exp_pos _).le)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hd hs).trans ?_)
  rw [add_comm, ← add_mul]
  exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)

/-- Backward images of points on a common section stay in the slow cone. -/
theorem slow_cone_of_section (hl : Real.exp b + δ ≤ Real.exp l)
    (ha : Real.exp l ≤ Real.exp a - δ)
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4)
    (he : (A p + v).1 = (A q + v).1) (i : ℕ) :
    ‖(S.past p i).1 - (S.past q i).1‖ ≤ ‖(S.past p i).2 - (S.past q i).2‖ := by
  by_cases h : p = q
  · simp [h]
  by_contra! hi
  have hc := S.tracks_of_cone hl ha hi.le 0 (Nat.zero_le _)
  simp only [past, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at hc
  have he' : (A p).1 = (A q).1 := add_right_cancel he
  let B := A - ContinuousLinearMap.id ℝ (Coord du ds)
  have hb := (norm_fst_le (B (p - q))).trans ((B.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
  change ‖(A (p - q) - (p - q)).1‖ ≤ 1 / 4 * ‖p - q‖ at hb
  rw [map_sub, Prod.fst_sub, Prod.fst_sub, he', sub_self, zero_sub, norm_neg, Prod.fst_sub] at hb
  linarith [norm_pos_iff.mpr (sub_ne_zero.mpr h)]

/-- A terminal displacement controls the entire segment on one affine section. -/
theorem past_le_of_section (hl : Real.exp b + δ ≤ Real.exp l)
    (ha : Real.exp l ≤ Real.exp a - δ)
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4)
    (he : (A p + v).1 = (A q + v).1) {n : ℕ} (i : ℕ) (hi : i ≤ n) :
    ‖S.past p i - S.past q i‖ ≤
      Real.exp (l * ((n : ℝ) - i)) * ‖S.past p n - S.past q n‖ := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i _ ih =>
    have h := S.slow_step_bound hl (-((i+1 : ℕ) : ℤ)) (S.past p (i+1)) (S.past q (i+1))
    rw [S.past_step, S.past_step] at h
    rw [Prod.norm_def (S.past p i - S.past q i), Prod.fst_sub, Prod.snd_sub,
      max_eq_right (S.slow_cone_of_section hl ha hA he i)]
    refine (h.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]
    congr 2
    ring

/-- At a tracked endpoint the slow cone gives a sharper bound at every depth. -/
theorem past_le_of_section_tracks (hl : Real.exp b + δ ≤ Real.exp l)
    (ha : Real.exp l ≤ Real.exp a - δ)
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ 1 / 4)
    (he : (A p + v).1 = (A q + v).1) {n : ℕ} (ht : S.Tracks t D n p q)
    (i : ℕ) (hi : i ≤ n) :
    ‖S.past p i - S.past q i‖ ≤
      D * Real.exp (-t * n) * Real.exp (l * ((n : ℝ) - i)) := by
  rw [mul_comm (D * _)]
  exact (S.past_le_of_section hl ha hA he i hi).trans
    (mul_le_mul_of_nonneg_left (ht n le_rfl) (Real.exp_pos _).le)

end SmoothDynamics.Pesin.GapSequence
