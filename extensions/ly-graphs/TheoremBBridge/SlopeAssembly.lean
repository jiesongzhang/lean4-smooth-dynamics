import TheoremBBridge.SlopeProducts

/-!
# Signed recurrences along the two types of orbit segments

The lower estimate follows a pulled-back witness to its endpoint.
For the upper estimate the slow component is indexed into the past,
where the two base points remain close at every depth.
-/

open Filter Set InvariantGraphs InvariantGraphs.DOscillation

namespace LedrappierYoung.StrongArc.LocalSlopes

variable {X Z : Type} [MetricSpace X] [MetricSpace Z] {f : X ≃ X} {x y : X}
    {u v : X → ℝ} {U V : ℕ → ℝ} {line : X → Z} {n : ℕ} {s R η t : ℝ}
    {arc : X → ℝ → X} {G : Set X} {b : TrackingBounds}

private theorem forward_step (H : LocalSlopes f line u v)
    (hc : ∀ i ≤ n, dist (f^[i] x) (f^[i] y) ≤ H.ρ)
    {i : ℕ} (hi : i < n) :
    |H.fast (f^[i+1] x) (f^[i+1] y) - H.coeff (f^[i] x) * H.fast (f^[i] x) (f^[i] y)| ≤
      H.K * dist (f^[i] x) (f^[i] y) ∧
    |H.slow (f^[i+1] x) (f^[i+1] y)| ≤
      H.θ * |H.slow (f^[i] x) (f^[i] y)| + H.K * dist (f^[i] x) (f^[i] y) := by
  have hp := hc (i+1) hi
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hp ⊢
  exact H.step _ _ (hc i hi.le) hp

private theorem backward_step (H : LocalSlopes f line u v)
    (hc : ∀ i : ℕ, dist (f.symm^[i] x) (f.symm^[i] y) ≤ H.ρ) (i : ℕ) :
    |H.slow (f.symm^[i] x) (f.symm^[i] y)| ≤ H.θ *
      |H.slow (f.symm^[i+1] x) (f.symm^[i+1] y)| +
        H.K * dist (f.symm^[i+1] x) (f.symm^[i+1] y) := by
  have h := H.step _ _ (hc (i+1))
    (by simpa only [Function.iterate_succ_apply', Equiv.apply_symm_apply] using hc i)
  simpa only [Function.iterate_succ_apply', Equiv.apply_symm_apply] using h.2

private theorem pull_error (H : LocalSlopes f line u v) (P : Products f x u v U V)
    {i : ℕ} (hb : V i / V n ≤ b.Q * b.q ^ (n-1-i))
    (hd : dist (f^[i] x) (f^[i] y) ≤ b.B * |s| * (U i / U n)) :
    H.K * dist (f^[i] x) (f^[i] y) ≤
      (H.params b).C * |s| * ((U (i+1) / V (i+1)) / (U n / V n)) * b.q ^ (n-1-i) := by
  have hB := zero_le_one.trans b.hB
  have h₁ := mul_le_mul_of_nonneg_left (P.fast_ratio_le hb) (mul_nonneg hB (abs_nonneg s))
  refine (mul_le_mul_of_nonneg_left (hd.trans h₁) H.hK).trans_eq ?_
  unfold params
  dsimp only
  ring

private theorem small_error (H : LocalSlopes f line u v) (P : Products f x u v U V)
    (b : TrackingBounds) {i : ℕ} {r : ℝ} (hr : 0 < r)
    (hd : dist (f^[i] x) (f^[i] y) ≤ b.B * r * U i) :
    H.K * dist (f^[i] x) (f^[i] y) ≤
      (H.params b).C * ((U (i+1) / V (i+1)) / (U i / V i)) * r * U i := by
  have hB := zero_le_one.trans b.hB
  have hC : H.K * b.B ≤ (H.params b).C :=
    le_mul_of_one_le_right (mul_nonneg H.hK hB) b.hQ
  have hh := le_mul_of_one_le_right (H.params b).hC (P.step_one i)
  refine (mul_le_mul_of_nonneg_left hd H.hK).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC.trans hh) hr.le)
    (P.fast_pos i).le

/-- Assemble the comparison used by the center-orbit theorem from the
same uniform constants at every return. -/
theorem comparisons (H : LocalSlopes f line u v) (P : Products f x u v U V)
    (T : Tracking f arc t G b R η x U V) (hR : 0 < R) (hη : 0 < η)
    (hrho : b.B * R ≤ H.ρ) (heta : b.B * η ≤ H.ρ) :
    SlopeComparisons f t line arc G (H.params b) R x U V := by
  have hB : 0 < b.B := one_pos.trans_le b.hB
  let D : ℕ → ℝ := fun i => H.coeff (f^[i] x)
  have hD (i : ℕ) : |D i| = (U (i+1) / V (i+1)) / (U i / V i) :=
    (H.magnitude _).trans (P.step_ratio i).symm
  constructor
  · rw [P.fast_zero, P.center_zero, div_one]
  · refine ⟨b.B * R, mul_pos hB hR, .of_forall fun n hn s hs => ?_⟩
    let y := f.symm^[n] (arc (f^[n] x) s)
    obtain ⟨hy, hd⟩ := T.pull n hn s hs
    have hb (i) (hi : i ≤ n) : dist (f^[i] x) (f^[i] y) ≤ b.B * |s| :=
      (hd i hi).trans (mul_le_of_le_one_right (mul_nonneg hB.le (abs_nonneg s))
        ((div_le_one (P.fast_pos n)).mpr (P.fast_mono hi)))
    have hc (i) (hi : i ≤ n) : dist (f^[i] x) (f^[i] y) ≤ H.ρ :=
      (hb i hi).trans ((mul_le_mul_of_nonneg_left hs.le hB.le).trans hrho)
    have hl := H.lower _ _ (hc 0 (Nat.zero_le _))
    refine ⟨hy, (pow_le_one₀ H.hθ H.hθlt.le).trans (P.ratio_one n), D,
      fun i => H.fast (f^[i] x) (f^[i] y), fun i => H.slow (f^[i] x) (f^[i] y),
      fun i _ => hD i, fun i hi => ?_, fun i hi => ?_, hl.1, hl.2, ?_⟩
    · exact (H.forward_step hc hi).1.trans
        (H.pull_error P (T.center n hn i hi) (hd i hi.le))
    · refine (H.forward_step hc hi).2.trans (add_le_add le_rfl ?_)
      exact (mul_le_mul_of_nonneg_left (hb i hi.le) H.hK).trans_eq (mul_assoc _ _ _).symm
    · have he : f^[n] y = arc (f^[n] x) s :=
        (show Function.LeftInverse (⇑f) (⇑f.symm) from f.apply_symm_apply).iterate n _
      have hu := H.upper _ _ (hc n le_rfl)
      rw [he] at hu
      refine hu.trans (mul_le_mul_of_nonneg_left ?_ H.hL.le)
      dsimp only
      rw [he]
      exact add_le_add (le_add_of_nonneg_left (abs_nonneg _)) le_rfl
  · refine ⟨H.M, η, hη, .of_forall fun n hn r hr hr' y hy => ?_⟩
    obtain ⟨hd, ht⟩ := T.small n hn r hr hr' y hy
    have hc (i) (hi : i ≤ n) : dist (f^[i] x) (f^[i] y) ≤ H.ρ := by
      refine (hd i hi).trans ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (P.fast_mono hi)
        hr.le).trans hr') hB.le).trans heta
    have hp (i : ℕ) : dist (f.symm^[i] x) (f.symm^[i] y) ≤ H.ρ :=
      (ht i).trans ((mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right hr.le
        (P.fast_one n)).trans hr') hB.le).trans heta)
    refine ⟨D, fun i => H.fast (f^[i] x) (f^[i] y),
      fun i => H.slow (f.symm^[i] x) (f.symm^[i] y), fun i _ => hD i,
      fun i hi => (H.forward_step hc hi).1.trans (H.small_error P b hr (hd i hi.le)),
      (H.bound _ _ (hc n le_rfl)).2, fun i => (H.bound _ _ (hp i)).1, fun i => ?_, ?_⟩
    · refine (H.backward_step hp i).trans (add_le_add le_rfl ?_)
      exact (mul_le_mul_of_nonneg_left (ht (i+1)) H.hK).trans_eq (mul_assoc _ _ _).symm
    · exact (H.upper _ _ (hp 0)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (le_add_of_nonneg_left hr.le) le_rfl) H.hL.le)

end LedrappierYoung.StrongArc.LocalSlopes
