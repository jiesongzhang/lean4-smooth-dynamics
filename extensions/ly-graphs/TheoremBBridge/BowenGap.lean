import TheoremBBridge.BowenWeighted

/-!
# Weighted entropy differences and the criterion for equality

A difference of entropy functions need not be monotone. Its values
on the successive slow coordinate sets are nonnegative for factors.
Summation by parts gives a nonnegative weighted difference, and every
nonzero value on this filtration contributes strictly positively.
-/

namespace InvariantGraphs.Bowen

noncomputable section

variable {ι : Type} {a : ι → ℝ} {h k : Finset ι → ℝ} {s d : Finset ι}

/-- Linearity of the weighted expression. -/
theorem weighted_sub (a : ι → ℝ) (h k : Finset ι → ℝ) (s : Finset ι) :
    weighted a (fun u => h u - k u) s = weighted a h s - weighted a k s := by
  unfold weighted
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem weighted_nonneg (ha : ∀ i, 0 < a i) (hh : Monotone h) (s : Finset ι) :
    0 ≤ weighted a h s := by
  apply Finset.sum_nonneg
  intro r hr
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
  apply div_nonneg _ (ha i).le
  apply sub_nonneg.mpr
  apply hh
  intro j hj
  obtain ⟨hj', hlt⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj', hlt.le⟩

/-- Deleting coordinates corresponds to intersecting the argument of
the entropy function with the retained set. -/
theorem weighted_restrict [DecidableEq ι] (a : ι → ℝ) (h : Finset ι → ℝ)
    (hd : d ⊆ s) : weighted a (fun u => h (u ∩ d)) s = weighted a h d := by
  unfold weighted
  have he (P : ι → Prop) [DecidablePred P] : s.filter P ∩ d = d.filter P := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hd h.1, h.2⟩, h.1⟩⟩
  simp_rw [he]
  symm
  apply Finset.sum_subset (Finset.image_mono a hd)
  intro r _ hr
  have heq : (d.filter fun i => a i ≤ r) = d.filter fun i => a i < r := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 fun e =>
      hr (Finset.mem_image.mpr ⟨i, h.1, e⟩)⟩, fun h => ⟨h.1, h.2.le⟩⟩
  rw [heq, sub_self, zero_div]

private theorem inner_filter {r t : ℝ} (a : ι → ℝ) (s : Finset ι) (ht : t < r) :
    ((s.filter fun i => a i < r).filter fun i => a i ≤ t) = s.filter fun i => a i ≤ t := by
  ext i
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_lt ht⟩, h.2⟩⟩

/-- Summation by parts with a variable endpoint coefficient. This is
also a quantitative lower bound by the entropy difference divided by
the fastest rate. -/
theorem weighted_remainder (ha : ∀ i, 0 < a i) (hh : ∀ u, 0 ≤ h u)
    (h0 : h ∅ = 0) (s : Finset ι) {t : ℝ} (ht : ∀ i ∈ s, t ≤ (a i)⁻¹) :
    0 ≤ weighted a h s - h s * t ∧
      (weighted a h s - h s * t = 0 ↔
       ∀ i ∈ s, t < (a i)⁻¹ → h (s.filter fun j => a j ≤ a i) = 0) := by
  classical
  induction s using Finset.strongInductionOn generalizing t with | _ s ih
  by_cases hs : s.Nonempty
  · obtain ⟨j, hj, hmax⟩ := s.exists_max_image a hs
    let d := s.filter fun i => a i < a j
    have hd : d ⊂ s := by
      refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (h hj)).2
    have hlt (i) (hi : i ∈ d) : (a j)⁻¹ < (a i)⁻¹ :=
      (inv_lt_inv₀ (ha j) (ha i)).mpr (Finset.mem_filter.mp hi).2
    obtain ⟨hn, he⟩ := ih d hd (fun i hi => (hlt i hi).le)
    have hlast := mul_nonneg (hh s) (sub_nonneg.mpr (ht j hj))
    have eq : weighted a h s - h s * t =
        (weighted a h d - h d * (a j)⁻¹) + h s * ((a j)⁻¹ - t) := by
      rw [weighted_drop h (Finset.mem_image.mpr ⟨j, hj, rfl⟩) hmax]
      unfold d
      ring
    rw [eq]
    refine ⟨add_nonneg hn hlast, ?_⟩
    rw [add_eq_zero_iff_of_nonneg hn hlast, he]
    constructor
    · rintro ⟨h₁, h₂⟩ i hi hti
      rcases (hmax i hi).eq_or_lt with hi' | hi'
      · rw [hi', Finset.filter_true_of_mem hmax]
        rw [hi'] at hti
        exact (mul_eq_zero.mp h₂).resolve_right (sub_pos.mpr hti).ne'
      · have hif : i ∈ d := Finset.mem_filter.mpr ⟨hi, hi'⟩
        rw [← inner_filter a s hi']
        exact h₁ i hif (hlt i hif)
    · intro h
      constructor
      · intro i hi hit
        have hi' := Finset.mem_filter.mp hi
        unfold d
        rw [inner_filter a s hi'.2]
        exact h i hi'.1 ((ht j hj).trans_lt hit)
      · rcases (ht j hj).eq_or_lt with heq | hlt'
        · rw [heq, sub_self, mul_zero]
        · have h' := h j hj hlt'
          rw [Finset.filter_true_of_mem hmax] at h'
          rw [h', zero_mul]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, h0]

/-- The two sets of entropy data agree at every rate cut. -/
def Agrees (a : ι → ℝ) (h k : Finset ι → ℝ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, h (s.filter fun j => a j ≤ a i) = k (s.filter fun j => a j ≤ a i)

theorem weighted_compare (ha : ∀ i, 0 < a i) (hh : ∀ u, k u ≤ h u)
    (h0 : h ∅ = k ∅) (s : Finset ι) :
    0 ≤ weighted a h s - weighted a k s ∧
      (weighted a h s - weighted a k s = 0 ↔ Agrees a h k s) := by
  have H := weighted_remainder ha (h := fun u => h u - k u)
    (fun u => sub_nonneg.mpr (hh u)) (sub_eq_zero.mpr h0) s
    (fun i _ => (inv_pos.mpr (ha i)).le)
  simpa only [weighted_sub, mul_zero, sub_zero, inv_pos, ha, true_implies,
    sub_eq_zero, Agrees] using H

theorem weighted_projection [DecidableEq ι] (ha : ∀ i, 0 < a i)
    (hh : Monotone h) (hd : d ⊆ s) :
    0 ≤ weighted a h s - weighted a h d ∧
      (weighted a h s - weighted a h d = 0 ↔ Agrees a h (fun u => h (u ∩ d)) s) := by
  have H := weighted_compare ha (h := h) (k := fun u => h (u ∩ d))
    (fun u => hh Finset.inter_subset_left) (by simp) s
  rwa [weighted_restrict _ _ hd] at H

end
end InvariantGraphs.Bowen
