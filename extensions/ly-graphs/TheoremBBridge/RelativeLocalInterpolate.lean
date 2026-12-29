import TheoremBBridge.RelativeLocalSpread

/-!
# Interpolating two radii simultaneously

At consecutive geometric scales the extension radius is compared from
below and the target radius from above. A fixed change of scale on the
target suffices.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Multifractal
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower
open SmoothDynamics.Subordinate SmoothDynamicsErgodic LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

local notation "V(" m ")" => EuclideanSpace ℝ (Fin m)

variable {Y X : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ Y} {T : X ≃ X} {π : Y → X} {C χ ψ d e a b u v : ℝ}
    {L J K : ℝ≥0} {S : Set Y} {E : Set X} {m : ℕ}
    {p q : Block X} {P Q : Block Y} {f : Y → V(m)}


private theorem scaled_rpow {c : ℝ} (hc : 0 < c) (χ e : ℝ) (n : ℕ) :
    (c * scale (-χ) n) ^ e = c ^ e * scale (e * -χ) n := by
  rw [Real.mul_rpow hc.le (scale_pos _ _).le, Real.rpow_def_of_pos (scale_pos _ _),
    scale,Real.log_exp,scale]
  congr 2
  ring

omit [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] in
theorem relative_lower_radii {x : X} {y : Y} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hχ : 0 < χ) (he : d < e)
    (h : ∀ᶠ n in atTop,
      μ.real (ball x (t * scale (-χ) n)) * scale (d * -χ) n ≤
        ν.real (ball y (c * scale (-χ) n))) :
    ∃ K > 0, ∀ᶠ r in 𝓝[>] (0:ℝ),
      μ.real (ball x (K*r)) * r ^ e ≤ ν.real (ball y r) := by
  classical
  let C := c * Real.exp χ
  have hC : 0 < C := mul_pos hc (Real.exp_pos _)
  let B := max (c ^ e) (C ^ e)
  have hB : 0 < B := lt_max_of_lt_left (Real.rpow_pos_of_pos hc e)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.and
    (eventually_mul_scale_lt hB (mul_lt_mul_of_neg_right he (neg_lt_zero.mpr hχ))))
  refine ⟨t/C,div_pos ht hC,?_⟩
  let s (n : ℕ) := c * scale (-χ) n
  have hs (n : ℕ) : 0 < s n := mul_pos hc (scale_pos _ _)
  have hl : Tendsto s atTop (𝓝 0) := by
    simpa only [s,mul_zero] using ((scale_rate (-χ)).tendsto_zero
      (neg_lt_zero.mpr hχ)).const_mul c
  filter_upwards [Ioo_mem_nhdsGT (lt_min (hs k) zero_lt_one)] with r hr
  have h : ∃ n : ℕ, k < n ∧ s n ≤ r :=
    ((eventually_gt_atTop k).and (hl.eventually_le_const hr.1)).exists
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find h ≠ 0 by have := (Nat.find_spec h).1; omega)
  have hf := Nat.find_spec h
  rw [hn] at hf
  have hkn : k ≤ n := Nat.le_of_lt_succ hf.1
  have hh : r < s n := by
    rcases hkn.eq_or_lt with rfl | hlt
    · exact (lt_min_iff.mp hr.2).1
    exact lt_of_not_ge fun hle => Nat.find_min h (show n < Nat.find h by omega) ⟨hlt, hle⟩

  have heq : s n = C * scale (-χ) (n+1) := by
    rw [show C = c * Real.exp χ from rfl, mul_assoc, scale, ← Real.exp_add,
      show s n = c * Real.exp (n * -χ) from rfl, Nat.cast_succ]
    congr 2
    ring
  rw [heq] at hh
  have hrx : t/C * r ≤ t * scale (-χ) (n+1) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hC).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hh.le ht.le])
  have hre : r ^ e ≤ B * scale (e * -χ) (n+1) := by
    rcases le_total 0 e with he' | he'
    · refine (Real.rpow_le_rpow hr.1.le hh.le he').trans ?_
      rw [scaled_rpow hC]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _ _).le
    refine (Real.rpow_le_rpow_of_nonpos (hs _) hf.2 he').trans ?_
    unfold s
    rw [scaled_rpow hc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (scale_pos _ _).le
  obtain ⟨h₁,h₂⟩ := hk (n+1) (by omega)
  refine (mul_le_mul (measureReal_mono (ball_subset_ball hrx)) (hre.trans h₂.le)
    (Real.rpow_nonneg hr.1.le _) measureReal_nonneg).trans ?_
  exact h₁.trans (measureReal_mono (ball_subset_ball hf.2))

end InvariantGraphs.TwoSided.Counting
