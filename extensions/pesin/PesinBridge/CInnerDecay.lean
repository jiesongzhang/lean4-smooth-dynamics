import PesinBridge.WindowBlocking

/-!
# A block inequality with an exponentially small error

The auxiliary sequence is the larger of the observed distance and a
decaying reference distance. Its logarithmic increments are bounded,
and a block estimate for the observed distance has no additive cost
for this larger quantity. Sliding the starting index through the block
makes it possible to use the ordinary ergodic theorem.
-/

open Finset

namespace InvariantGraphs

variable {K J D r : ℝ} {m : ℕ}

private theorem reciprocal_bound {x y A : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x⁻¹ ≤ A * y⁻¹ ↔ y ≤ A * x := by
  rw [← div_eq_mul_inv, le_div_iff₀ hy, inv_mul_eq_div, div_le_iff₀ hx]

/-- The scale D can be chosen before observing the sequence. The logarithmic
error C depends only on the two one-step bounds, the rate and block length. -/
theorem forward_block_decay (hm : 0 < m) (hK : 0 ≤ K) (hJ : 0 ≤ J) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 < D → ∀ v A : ℕ → ℝ,
      v 0 ≤ D → (∀ i, v (i+1) ≤ K * v i) → (∀ i, v i ≤ J * v (i+1)) →
      (∀ i, r ≤ A i) →
      (∀ i, v (i+m) ≤ Real.exp ((m : ℝ) * A i) * v i ∨
        v (i+m) ≤ D * Real.exp (r * ((i+m : ℕ) : ℝ))) →
      ∀ n, v n ≤ Real.exp (C + ∑ i ∈ Ico 0 n, A i) * D := by
  let M := K + J + Real.exp r + Real.exp (-r) + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hpos := zero_lt_one.trans_le hM
  obtain ⟨C, hC, hblock⟩ := windowBlocking hm (Real.log_nonneg hM)
  refine ⟨C, hC, ?_⟩
  intro D hD v A hv hnext hprev hr halt
  let q := fun i : ℕ => D * Real.exp (r * i)
  let w := fun i : ℕ => max (v i) (q i)
  have hq (i) : 0 < q i := by unfold q; positivity
  have hvw i : v i ≤ w i := le_max_left _ _
  have hqw i : q i ≤ w i := le_max_right _ _
  have hw i := (hq i).trans_le (hqw i)
  have hlog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ M * b) :
      Real.log a - Real.log b ≤ Real.log M := by
    rw [sub_le_iff_le_add, ← Real.log_mul hpos.ne' hb.ne']
    exact Real.log_le_log ha h
  have hbd (i : ℕ) : |Real.log (w i)⁻¹ - Real.log (w (i+1))⁻¹| ≤ Real.log M := by
    rw [Real.log_inv, Real.log_inv, neg_sub_neg, abs_sub_le_iff]
    have hr' := Real.exp_pos r
    have hm' := Real.exp_pos (-r)
    constructor
    · apply hlog (hw _) (hw i)
      apply max_le
      · exact (hnext i).trans ((mul_le_mul_of_nonneg_left (hvw i) hK).trans
          (mul_le_mul_of_nonneg_right (by unfold M; linarith) (hw i).le))
      · have hq' : q (i+1) = Real.exp r * q i := by
          unfold q
          rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add]
          ring
        exact hq'.le.trans (mul_le_mul (by unfold M; linarith) (hqw i) (hq _).le hpos.le)
    · apply hlog (hw i) (hw _)
      apply max_le
      · exact (hprev i).trans ((mul_le_mul_of_nonneg_left (hvw (i+1)) hJ).trans
          (mul_le_mul_of_nonneg_right (by unfold M; linarith) (hw _).le))
      · have hq' : q i = Real.exp (-r) * q (i+1) := by
          unfold q
          rw [mul_left_comm, ← Real.exp_add, Nat.cast_succ,
            show -r + r * ((i : ℝ)+1) = r*i by ring]
        exact hq'.le.trans (mul_le_mul (by unfold M; linarith) (hqw (i+1)) (hq _).le hpos.le)
  obtain ⟨L, hL, hprod, hlocal⟩ :=
    hblock (fun i => (w i)⁻¹) A (fun i => inv_pos.mpr (hw _)) hbd
  have hstep (i : ℕ) : w (i+1) ≤ L i * w i := by
    have hsmall : q (i+m) ≤ Real.exp (m * A i) * w i := by
      have he : q (i+m) = Real.exp (m * r) * q i := by
        unfold q
        rw [Nat.cast_add, mul_add, Real.exp_add, mul_comm (m : ℝ) r]
        ring
      rw [he]
      exact mul_le_mul (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hr i) (Nat.cast_nonneg _))) (hqw i)
        (hq _).le (Real.exp_pos _).le
    apply (reciprocal_bound (hw i) (hw (i+1))).mp
    apply hlocal
    apply (reciprocal_bound (hw i) (hw (i+m))).mpr
    refine max_le ?_ hsmall
    rcases halt i with ha | ha
    · exact ha.trans (mul_le_mul_of_nonneg_left (hvw i) (Real.exp_pos _).le)
    · exact ha.trans hsmall
  have hall (n : ℕ) : w n ≤ (∏ i ∈ Ico 0 n, L i) * D := by
    induction n with
    | zero => simpa [w, q] using hv
    | succ n ih =>
      rw [prod_Ico_succ_top (Nat.zero_le n), mul_comm _ (L n), mul_assoc]
      exact (hstep n).trans (mul_le_mul_of_nonneg_left ih (hL n).le)
  intro n
  exact (hvw n).trans ((hall n).trans
    (mul_le_mul_of_nonneg_right (hprod 0 n (Nat.zero_le n)) hD.le))

end InvariantGraphs
