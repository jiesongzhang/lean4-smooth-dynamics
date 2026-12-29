import TheoremBBridge.SlopeObservation

/-!
# A quantitative neighbourhood of a three-line model

Use the operator norm for the derivative and the Hausdorff distance
between the two pairs of antipodal generators for line directions.
No choice of orientation occurs in the resulting bounds.
-/

namespace LedrappierYoung.StrongArc

variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem antipodes_norm_le (A : W →L[ℝ] Z) (u v : W) :
    |‖A u‖ - ‖A v‖| ≤ ‖A‖ * dist (antipodes u) (antipodes v) := by
  rw [dist_antipodes, chord, mul_min_of_nonneg _ _ (norm_nonneg _), abs_sub_comm]
  refine le_min ((abs_norm_sub_norm_le _ _).trans ?_) ?_
  · rw [← map_sub]
    exact A.le_opNorm _
  have h := abs_norm_sub_norm_le (A v) (A (-u))
  rw [← map_sub, sub_neg_eq_add, map_neg, norm_neg] at h
  exact h.trans (A.le_opNorm _)

/-- Separate the error in the operator from the error in its input line. -/
theorem action_norm_error (D A : W →L[ℝ] Z) {u : W} (hu : ‖u‖ = 1) (v : W) :
    |‖D u‖ - ‖A v‖| ≤ ‖D - A‖ + ‖A‖ * dist (antipodes u) (antipodes v) := by
  refine (abs_sub_le _ ‖A u‖ _).trans (add_le_add ?_ (antipodes_norm_le A u v))
  exact (abs_norm_sub_norm_le _ _).trans (((D-A).le_opNorm u).trans_eq (by rw [hu,mul_one]))

noncomputable def windowRadius (A : W →L[ℝ] W) (e : Fin 3 → W) :=
  min (1 - ‖A (e 0)‖) (‖A (e 2)‖ - 1) / (4 * (1 + ‖A‖))

theorem windowRadius_pos {A : W →L[ℝ] W} {e : Fin 3 → W}
    (hs : ‖A (e 0)‖ < 1) (hu : 1 < ‖A (e 2)‖) : 0 < windowRadius A e :=
  div_pos (lt_min (sub_pos.mpr hs) (sub_pos.mpr hu)) (by positivity)

/-- All inequalities are strict even at the allowed limits on the errors
in the expansion factors. -/
private theorem six_gaps {s c u s₀ u₀ r : ℝ}
    (hs : s ≤ s₀ + r) (hc : |c - 1| ≤ r) (hu : u₀ - r ≤ u)
    (h₁ : 4 * r ≤ 1 - s₀) (h₂ : 4 * r ≤ u₀ - 1)
    (hr : 0 < r) (hr' : r < 1) :
    s < c ∧ c < u ∧ 1 < u ∧ c^2 < u ∧ s < 1 ∧ s < c^2 := by
  obtain ⟨hcl,hcu⟩ := abs_le.mp hc
  have hlow : s ≤ 1 - 3 * r := by linarith
  have high : 1 + 3 * r ≤ u := by linarith
  have hsq : c^2 ≤ (1 + r)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine ⟨by linarith,by linarith,by linarith,?_,by linarith,?_⟩
  · exact hsq.trans_lt ((show (1 + r)^2 < 1 + 3 * r by
      nlinarith [mul_pos hr (sub_pos.mpr hr')]).trans_le high)
  nlinarith [sq_nonneg (c-1)]

theorem expansion_window {A : W →L[ℝ] W} {e : Fin 3 → W}
    (hs : ‖A (e 0)‖ < 1) (hc : ‖A (e 1)‖ = 1) (hu : 1 < ‖A (e 2)‖)
    {d : Fin 3 → ℝ} (hd : ∀ i, |d i - ‖A (e i)‖| ≤ (1 + ‖A‖) * windowRadius A e) :
    d 0 < d 1 ∧ d 1 < d 2 ∧ 1 < d 2 ∧ d 1 ^ 2 < d 2 ∧ d 0 < 1 ∧ d 0 < d 1 ^ 2 := by
  let r := (1 + ‖A‖) * windowRadius A e
  have hr : 0 < r := mul_pos (by positivity) (windowRadius_pos hs hu)
  have he : 4 * r = min (1 - ‖A (e 0)‖) (‖A (e 2)‖ - 1) := by
    unfold r windowRadius
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have h₁ := he.trans_le (min_le_left _ _)
  have h₂ := he.trans_le (min_le_right _ _)
  refine six_gaps ?_ ?_ ?_ h₁ h₂ hr (by linarith [norm_nonneg (A (e 0))])
  · exact sub_le_iff_le_add'.mp (abs_le.mp (hd 0)).2
  · rw [← hc]
    exact hd 1
  exact sub_le_comm.mp (by linarith only [(abs_le.mp (hd 2)).1] : ‖A (e 2)‖ - d 2 ≤ r)

end LedrappierYoung.StrongArc
