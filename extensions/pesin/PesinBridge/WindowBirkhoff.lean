import ErgodicTheory.Ergodic.Birkhoff

/-!
# Measurable upper bounds on backward Birkhoff sums

A strict upper bound on the mean gives a uniform linear upper bound on
every segment of a typical backward orbit, at the expense of an arbitrarily
small coefficient times the initial index and a measurable additive term.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace InvariantGraphs

variable {X : Type*} {T : X → X} {A : X → ℝ} {u e : ℝ}

/-- Bound all segment sums using the two tails of the prefix averages. -/
private theorem window_sum_of_tendsto {x : X} {m : ℝ}
    (h : Tendsto (fun n => birkhoffAverage ℝ T A n x) atTop (𝓝 m))
    (hu : m < u) (heps : 0 < e) :
    ∃ G : ℕ, ∀ i k : ℕ, i ≤ k →
      ∑ j ∈ Finset.Ico i k, A (T^[j] x) ≤ (G : ℝ) + u * ((k : ℝ) - i) + e * i := by
  obtain ⟨v, hmv, hv⟩ := exists_between (lt_min hu (lt_add_of_pos_right m heps))
  obtain ⟨hvu, hve⟩ := lt_min_iff.mp hv
  let S := fun n => birkhoffSum T A n x
  have hb : ∀ᶠ n : ℕ in atTop, (v - e) * n ≤ S n ∧ S n ≤ v * n := by
    filter_upwards [h.eventually_const_lt (show v - e < m by linarith only [hve]),
      h.eventually_lt_const hmv, eventually_gt_atTop (0 : ℕ)] with n hl hr hn
    have ha : birkhoffAverage ℝ T A n x = S n / n := by
      simp only [birkhoffAverage, S, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [ha] at hl hr
    exact ⟨((lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hl).le,
      ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hr).le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  let R := fun n : ℕ => max ((v - e) * n - S n) (S n - v * n)
  obtain ⟨C, hC⟩ := ((Set.finite_Iio N).image R).bddAbove
  have hR (n : ℕ) : R n ≤ max C 0 := by
    rcases lt_or_ge n N with hn | hn
    · exact (hC (mem_image_of_mem R hn)).trans (le_max_left _ _)
    · exact (max_le (sub_nonpos.mpr (hN n hn).1)
        (sub_nonpos.mpr (hN n hn).2)).trans (le_max_right _ _)
  refine ⟨⌈2 * max C 0⌉₊, fun i k hik => ?_⟩
  have hs : ∑ j ∈ Finset.Ico i k, A (T^[j] x) = S k - S i := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact Finset.sum_range_add_sum_Ico _ hik
  rw [hs]
  have hl := (max_le_iff.mp (hR i)).1
  have hr := (max_le_iff.mp (hR k)).2
  have hd : v * ((k : ℝ) - i) ≤ u * ((k : ℝ) - i) :=
    mul_le_mul_of_nonneg_right hvu.le (sub_nonneg.mpr (Nat.cast_le.mpr hik))
  linarith only [hl, hr, hd, Nat.le_ceil (2 * max C 0)]

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ X}

/-- One measurable natural-number bound works simultaneously for all
backward orbit segments with endpoints `i ≤ k`. -/
theorem window_birkhoff (he : Ergodic f μ) (hi : Measurable f.symm) (hA : Measurable A)
    (hint : Integrable A μ) (hu : (∫ x, A x ∂μ) < u) (heps : 0 < e) :
    ∃ G : X → ℕ, Measurable G ∧ ∀ᵐ x ∂μ, ∀ i k : ℕ, i ≤ k →
      ∑ h ∈ Finset.Ico i k, A (f.symm^[h] x) ≤ (G x : ℝ) + u * ((k : ℝ) - i) + e * i := by
  classical
  let F : X ≃ᵐ X := ⟨f, he.measurable, hi⟩
  have hb : Ergodic f.symm μ := (show Ergodic F μ from he).symm
  let B := fun n : ℕ => {x | ∀ i k : ℕ, i ≤ k →
    ∑ h ∈ Finset.Ico i k, A (f.symm^[h] x) ≤ (n : ℝ) + u * ((k : ℝ) - i) + e * i}
  have hB (n : ℕ) : MeasurableSet (B n) := by
    simp only [B, ofPred_forall]
    refine .iInter fun i => .iInter fun k => .iInter fun _ => ?_
    exact measurableSet_le (Finset.measurable_sum _ (fun j _ => hA.comp (hi.iterate j)))
      measurable_const
  let D := ⋃ n, B n
  have hD : MeasurableSet D := .iUnion hB
  let W := fun (x : X) (n : ℕ) => x ∈ B n ∨ x ∉ D
  have hW (x : X) : ∃ n, W x n := by
    by_cases hx : x ∈ D
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr hx⟩
  refine ⟨fun x => Nat.find (hW x), measurable_find hW (fun n => (hB n).union hD.compl), ?_⟩
  filter_upwards [ErgodicTheory.tendsto_birkhoffAverage_ae_integral hb hint] with x hx
  have hxD : x ∈ D := mem_iUnion.mpr (window_sum_of_tendsto hx hu heps)
  exact (Nat.find_spec (hW x)).resolve_right (not_not.mpr hxD)

end InvariantGraphs
