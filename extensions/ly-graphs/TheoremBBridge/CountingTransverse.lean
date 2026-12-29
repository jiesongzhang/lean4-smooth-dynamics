import TheoremBBridge.CountingVisit

/-!
# Transversality from prefix estimates in the two time directions

The two matches between small balls may have different witnesses. Apply
the contracting prefix estimates separately to the two matching pairs.
Lipschitz continuity controls the error from changing the witnesses to the
centers at a fixed pair of times. A midpoint test then controls the central
distance at the same exponential scale.
-/

open Filter MeasureTheory Metric Set LedrappierYoung
open SmoothDynamics.GrowthTransport SmoothDynamics.Subordinate
open scoped NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X I J : Type} [MetricSpace X] {T : X ≃ X} {p : X → I} {q : X → J}
    {E S U : Set X} {L K : ℝ≥0} {a b χ : ℝ}

private theorem endpoint {n m : ℕ} {x z : X} (hl : LipschitzWith L T)
    (hE : E ⊆ S) (hc : χ ≤ a)
    (hd : ∀ u ∈ S, ∀ v, Names T p n u v →
      dist (T^[m] u) (T^[m] v) ≤ 1 / 2 * dist u v + scale (-a) n)
    (h : Match E (scale (-χ) n) (Names T p n) x z) :
    dist (T^[m] z) (T^[m] x) ≤
      dist z x / 2 + (2*(L:ℝ)^m + 2) * scale (-χ) n := by
  obtain ⟨u, hu, hux, v, _, hvz, he⟩ := h
  have hscale : scale (-a) n ≤ scale (-χ) n :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hc) (Nat.cast_nonneg _))
  have h₁ := (hl.iterate m).dist_le_mul_of_le hux.le
  have h₂ := (hl.iterate m).dist_le_mul_of_le hvz.le
  rw [NNReal.coe_pow] at h₁ h₂
  have h₃ := hd u (hE hu) v he
  rw [dist_comm (T^[m] u) (T^[m] v)] at h₃
  rw [dist_comm (T^[m] v) (T^[m] z)] at h₂
  have h₄ : dist u v ≤ dist z x + 2 * scale (-χ) n := by
    linarith only [dist_triangle_right u v x, dist_triangle v z x, hux, hvz]
  linarith only [dist_triangle (T^[m] z) (T^[m] v) (T^[m] x),
    dist_triangle (T^[m] v) (T^[m] u) (T^[m] x), h₁, h₂, h₃, h₄, hscale]

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsProbabilityMeasure μ] {A B : Label X}

/-- Positive patches in the two directions need not overlap. The
transversality estimate is obtained on a new positive patch. -/
theorem transverse (H : Direction μ T A) (ht : Ergodic T μ)
    (hf : LipschitzWith L T) (hb : LipschitzWith K T.symm)
    (hS : MeasurableSet S) (hs : 0 < μ S) (ha : 0 < a) (h₁ : PrefixDecay T S p a)
    (hU : MeasurableSet U) (hu : 0 < μ U) (hb' : 0 < b) (h₂ : PrefixDecay T.symm U q b) :
    ∃ (E : Set X) (χ : ℝ) (r s : ℕ → ℝ), MeasurableSet E ∧ 0 < μ E ∧ 0 < χ ∧
      HasRate r (-χ) ∧ HasRate s (-χ) ∧
      ∀ᶠ n in atTop, TransverseAt E (r n) (s n) (Names T p n) (Names T.symm q n) := by
  obtain ⟨j, _, hj⟩ := positive_hit ht hu hS hs (Eventually.of_forall fun _ => trivial)
  have hp := h₁.shift hf ha j
  obtain ⟨m, E, ⟨hm, hm'⟩, hE, hEm, he, hc⟩ :=
    H.midpoint ht hf.continuous hb.continuous (hU.inter (ht.measurable.iterate j hS))
      hj ((hp (1/2) (by norm_num)).and (h₂ (1/2) (by norm_num)))
  let χ := min (a/2) b
  let C := max (2*(L:ℝ)^m + 2) (2*(K:ℝ)^m + 2)
  have hC : 0 < C := (show 0 < 2*(L:ℝ)^m + 2 by positivity).trans_le (le_max_left _ _)
  have hs' := (hasRate_const (show 0 < 2*C + 1 by positivity)).mul (scale_rate (-χ))
  rw [zero_add] at hs'
  refine ⟨E, χ, scale (-χ), _, hEm, he, lt_min (half_pos ha) hb', scale_rate _, hs', ?_⟩
  filter_upwards [hm, hm'] with n hn hn' x hx z hz hp' hq'
  have hleft := endpoint hf (fun _ h => (hE h).2) (min_le_left _ b) hn hp'
  have hright := endpoint hb (fun _ h => (hE h).1) (min_le_right (a/2) _) hn' hq'
  have hl : dist z x ≤ dist z x / 2 + C * scale (-χ) n := by
    refine (hc x hx z hz).trans (max_le (hleft.trans ?_) (hright.trans ?_))
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (scale_pos _ _).le)
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _ _).le)
  linarith only [hl, scale_pos (-χ) n]

end InvariantGraphs.TwoSided.Counting
