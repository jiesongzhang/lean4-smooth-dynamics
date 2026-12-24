import PesinBridge.SequencePast

/-!
# Propagating horizontal cones along a finite backward segment

Two paths with the same slow coordinate at their deepest time are
automatically in the horizontal cone there. Applying the chart maps
in forward order controls the whole segment. No negative exponent on
the slow block is needed.
-/

open Set
open RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin.GapSequence

variable {du ds : ℕ} {a b K δ t : ℝ} (S : GapSequence du ds a b K δ)

/-- An admissible error tolerance depends only on the gap and the
chosen intermediate rate. -/
theorem exists_cone_error (ht : max 0 b < t) (ha : t < a) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      Real.exp b + δ ≤ Real.exp t ∧ Real.exp t ≤ Real.exp a - δ := by
  have h₁ := Real.exp_lt_exp.mpr ((le_max_right _ _).trans_lt ht)
  have h₂ := Real.exp_lt_exp.mpr ha
  refine ⟨min (Real.exp t - Real.exp b) (Real.exp a - Real.exp t),
    lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂), fun δ hδ => ?_⟩
  obtain ⟨h, h'⟩ := lt_min_iff.mp hδ.2
  constructor <;> linarith

/-- The slow component of the output is no larger than the lower
bound for the fast component. This uses the max norm on coordinates. -/
theorem cone_step (ht : Real.exp b + δ ≤ Real.exp t) (ha : Real.exp t ≤ Real.exp a - δ)
    (i : ℤ) {p q : Coord du ds} (h : ‖p.2 - q.2‖ ≤ ‖p.1 - q.1‖) :
    ‖(S.F i p).2 - (S.F i q).2‖ ≤ Real.exp t * ‖p.1 - q.1‖ ∧
    Real.exp t * ‖p.1 - q.1‖ ≤ ‖(S.F i p).1 - (S.F i q).1‖ := by
  let L := fderiv ℝ (S.F i) 0
  have hdev : ‖(S.F i p - S.F i q) - L (p - q)‖ ≤ δ * ‖p.1 - q.1‖ := by
    have hl := (S.lip i).norm_sub_le p q
    rw [sub_sub_sub_comm, ← map_sub (fderiv ℝ (S.F i) 0), Real.coe_toNNReal _ S.δ_pos.le,
      Prod.norm_def (p - q), Prod.fst_sub, Prod.snd_sub, max_eq_left h] at hl
    exact hl
  obtain ⟨hfast, hf⟩ := S.fast i (p.1 - q.1)
  obtain ⟨hslow, hs⟩ := S.slow i (p.2 - q.2)
  have hsplit : L (p - q) = L (p.1 - q.1, 0) + L (0, p.2 - q.2) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  rw [hsplit, Prod.norm_def] at hdev
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, L, hfast, hslow,
    zero_add, add_zero, max_le_iff] at hdev
  constructor
  · refine (norm_le_norm_sub_add _ _).trans ((add_le_add hdev.2 (hs.trans
      (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le))).trans ?_)
    rw [add_comm, ← add_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  · have h₁ := (mul_le_mul_of_nonneg_right ha (norm_nonneg (p.1 - q.1)))
    rw [sub_mul] at h₁
    rw [norm_sub_rev] at hdev
    exact h₁.trans ((sub_le_sub_right hf _).trans
      (sub_le_iff_le_add'.mpr ((norm_le_norm_sub_add _ _).trans
        (add_le_add hdev.1 le_rfl))))

/-- A terminal cone condition controls all previous depths. -/
theorem tracks_of_cone (ht : Real.exp b + δ ≤ Real.exp t) (ha : Real.exp t ≤ Real.exp a - δ)
    {p q : Coord du ds} {n : ℕ}
    (hn : ‖(S.past p n).2 - (S.past q n).2‖ ≤ ‖(S.past p n).1 - (S.past q n).1‖) :
    S.Tracks t ‖p.1 - q.1‖ n p q := by
  let F (i : ℕ) := ‖(S.past p i).1 - (S.past q i).1‖
  let G (i : ℕ) := ‖(S.past p i).2 - (S.past q i).2‖
  have step (i : ℕ) (hi : G (i+1) ≤ F (i+1)) :
      G i ≤ Real.exp t * F (i+1) ∧ Real.exp t * F (i+1) ≤ F i := by
    have h := S.cone_step ht ha (-((i+1 : ℕ) : ℤ)) (p := S.past p (i+1))
      (q := S.past q (i+1)) hi
    rw [S.past_step, S.past_step] at h
    exact h
  have hc : ∀ i ≤ n, G i ≤ F i := fun j hj => Nat.decreasingInduction
    (fun i _ h => (step i h).1.trans (step i h).2) hn hj
  intro i hi
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_eq_left (hc i hi)]
  induction i with
  | zero => simp [F, past]
  | succ i ih =>
    have hs := (step i (hc _ hi)).2.trans (ih (Nat.le_of_succ_le hi))
    rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, ← mul_assoc, Real.exp_neg,
      le_mul_inv_iff₀ (Real.exp_pos _), mul_comm (F _)]
    exact hs

/-- Equal slow coordinates at the deepest time give exponential
tracking, with the exact horizontal displacement as the initial bound. -/
theorem tracks_of_equal_slow (ht : Real.exp b + δ ≤ Real.exp t)
    (ha : Real.exp t ≤ Real.exp a - δ) {p q : Coord du ds} {n : ℕ}
    (hn : (S.past p n).2 = (S.past q n).2) :
    S.Tracks t ‖p.1 - q.1‖ n p q := by
  apply S.tracks_of_cone ht ha
  rw [hn, sub_self, norm_zero]
  exact norm_nonneg _

end SmoothDynamics.Pesin.GapSequence
