import PesinBridge.SlowCone

/-!
# Pairwise contraction from a weak exponential test

A pair tracking at a rate strictly larger than the slow cone bound
must belong to the fast cone at every backward time. The resulting
estimate is proportional to the initial distance of the two points,
even when the input tracking estimate was only absolute.
-/

open Set Filter Topology
open RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin.GapSequence

variable {du ds : ℕ} {a b K δ l t D r : ℝ} (S : GapSequence du ds a b K δ)
  {p q : Coord du ds}

theorem tracks_of_all (hl : Real.exp b + δ ≤ Real.exp l)
    (ha : Real.exp r ≤ Real.exp a - δ) (hlt : l < t) (htr : t < r)
    (h : ∀ n, S.Tracks t D n p q) (n : ℕ) :
    ‖S.past p n - S.past q n‖ ≤ ‖p - q‖ * Real.exp (-r * n) := by
  let F (i : ℕ) := ‖(S.past p i).1 - (S.past q i).1‖
  let G (i : ℕ) := ‖(S.past p i).2 - (S.past q i).2‖
  have hc : G n ≤ F n := by
    by_contra! hbad
    have hb (i : ℕ) (hi : n ≤ i) : F i < G i := by
      induction hi with
      | refl => exact hbad
      | @step i hi ih =>
        by_contra! hfast
        have hh := S.cone_step (hl.trans (Real.exp_le_exp.mpr (hlt.trans htr).le)) ha
          (-((i+1 : ℕ) : ℤ)) (p := S.past p (i+1)) (q := S.past q (i+1)) hfast
        rw [S.past_step, S.past_step] at hh
        exact ih.not_ge (hh.1.trans hh.2)
    have hg (i : ℕ) (hi : n ≤ i) :
        Real.exp (l * n) * G n ≤ Real.exp (l * i) * G i := by
      induction hi with
      | refl => exact le_rfl
      | @step i hi ih =>
        have hh := S.slow_step_bound hl (-((i+1 : ℕ) : ℤ)) (S.past p (i+1)) (S.past q (i+1))
        rw [S.past_step, S.past_step, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
          max_eq_right (hb _ (Nat.le_succ_of_le hi)).le] at hh
        rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, mul_assoc]
        exact ih.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    have hlim : Tendsto (fun i : ℕ => D * Real.exp ((l-t) * i)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr hlt))).const_mul D
    have hp : 0 < G n := (norm_nonneg _).trans_lt hbad
    have hm : Real.exp (l * n) * G n ≤ 0 := by
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
      intro i
      by_cases hn : n ≤ i
      · have hu : G i ≤ D * Real.exp (-t * i) :=
          (norm_snd_le (S.past p i - S.past q i)).trans (h i i le_rfl)
        refine (hg i hn).trans ((mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq ?_)
        rw [mul_left_comm, ← Real.exp_add, sub_mul, neg_mul, sub_eq_add_neg]
      · have hu : G n ≤ D * Real.exp (-t * n) :=
          (norm_snd_le (S.past p n - S.past q n)).trans (h n n le_rfl)
        have hD := pos_of_mul_pos_left (hp.trans_le hu) (Real.exp_pos _).le
        refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans ?_
        rw [mul_left_comm, ← Real.exp_add, neg_mul, ← sub_eq_add_neg, ← sub_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (le_of_not_ge hn)) (sub_nonpos.mpr hlt.le))) hD.le
    exact (mul_pos (Real.exp_pos _) hp).not_ge hm
  have hh := S.tracks_of_cone (hl.trans (Real.exp_le_exp.mpr (hlt.trans htr).le)) ha
    (p := p) (q := q) (n := n) hc n le_rfl
  exact hh.trans (mul_le_mul_of_nonneg_right (norm_fst_le (p - q)) (Real.exp_pos _).le)

end SmoothDynamics.Pesin.GapSequence
