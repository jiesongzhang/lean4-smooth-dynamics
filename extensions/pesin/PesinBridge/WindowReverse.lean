import PesinBridge.WindowVertical
import PesinBridge.WindowSelection

/-!
# Reversing the forward vertical estimate

The selected forward block begins at the negative iterate of its endpoint.
Its expansion rate is pulled back by the same iterate, preserving its mean.
The inverse base map and the projection compare the neighborhood of that
starting point to the one-step graph distance used by the backward recurrence.
-/

open Filter MeasureTheory
open scoped Topology NNReal

namespace InvariantGraphs

variable {X Z : Type} [MetricSpace X] [MetricSpace Z] {f : X ≃ X} {F : Z ≃ Z}
    {φ : X → Z} {p : Z → X} {K L L' J : ℝ≥0}

omit [MetricSpace X] in
/-- The logarithmic change in graph distance is bounded even with the
convention for the logarithm of zero on the diagonal. -/
private theorem window_log_dist (hF : LipschitzWith L F)
    (hFi : LipschitzWith L' F.symm) (hinj : Function.Injective φ)
    (hφ : Function.Semiconj φ f F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y,
      |Real.log (dist (φ x) (φ y)) -
        Real.log (dist (φ (f.symm x)) (φ (f.symm y)))| ≤ B := by
  let M := (L : ℝ) + (L' : ℝ) + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hlog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ M * b) :
      Real.log a - Real.log b ≤ Real.log M := by
    rw [sub_le_iff_le_add, ← Real.log_mul hpos.ne' hb.ne']
    exact Real.log_le_log ha h
  have hback : Function.Semiconj φ f.symm F.symm := by
    intro z
    apply F.injective
    rw [← hφ, f.apply_symm_apply, F.apply_symm_apply]
  refine ⟨Real.log M, Real.log_nonneg hM, ?_⟩
  intro x y
  by_cases hxy : x = y
  · simpa [hxy] using Real.log_nonneg hM
  have h₁ := dist_pos.mpr (hinj.ne hxy)
  have h₂ := dist_pos.mpr (hinj.ne (f.symm.injective.ne hxy))
  rw [abs_sub_le_iff]
  constructor
  · apply hlog h₁ h₂
    have h := hF.dist_le_mul (φ (f.symm x)) (φ (f.symm y))
    rw [← hφ, ← hφ, f.apply_symm_apply, f.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by unfold M; linarith only [L'.coe_nonneg]) h₂.le)
  · apply hlog h₂ h₁
    rw [hback x, hback y]
    exact (hFi.dist_le_mul (φ x) (φ y)).trans (mul_le_mul_of_nonneg_right
      (by unfold M; linarith only [L.coe_nonneg]) h₁.le)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r u e : ℝ}

/-- A local forward estimate at almost every point, for all sufficiently
large block lengths, suffices for a uniform backward recurrence on blocks. -/
theorem verticalWindowBound_of_local (he : Ergodic f μ) (hi : LipschitzWith K f.symm)
    (hF : LipschitzWith L F) (hFi : LipschitzWith L' F.symm)
    (hp : LipschitzWith J p) (hm : Continuous φ) (hid : Function.LeftInverse p φ)
    (hφ : Function.Semiconj φ f F) (hr : 0 < r) (hru : r < u) (heps : 0 < e)
    (hloc : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ Real.exp ((m : ℝ) * r) * dist (φ x) (φ y) ∨
      dist (φ (f^[m] x)) (φ (f^[m] y)) ≤ C * dist x y) :
    VerticalWindowBound μ f φ u e := by
  obtain ⟨m, hm', C, δ, hC, hδ, A, hA, hint, hmean, hstep⟩ :=
    window_selection hm hφ hF hr hru hloc
  have hmeas := hi.continuous.measurable
  let T : X ≃ᵐ X := ⟨f, he.measurable, hmeas⟩
  have hpres : MeasurePreserving f.symm μ μ := MeasurePreserving.symm T he.toMeasurePreserving
  have hiter := hpres.iterate m
  have hmean' : (∫ x, (A ∘ f.symm^[m]) x ∂μ) < u := by
    simp only [Function.comp_apply]
    rw [← integral_map hiter.measurable.aemeasurable hA.aestronglyMeasurable, hiter.map_eq]
    exact hmean
  let B := ((K ^ (m-1) : ℝ≥0) : ℝ) + 1
  let R := (J : ℝ) + 1
  have hB : 0 < B := by unfold B; positivity
  have hR : 0 < R := by unfold R; positivity
  have hback (x y : X) :
      dist (f.symm^[m] x) (f.symm^[m] y) ≤ B * dist (f.symm x) (f.symm y) := by
    have h := (hi.iterate (m-1)).dist_le_mul (f.symm x) (f.symm y)
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
      show (m-1).succ = m by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  have hsmall : 0 < δ / 2 / (B * R) := div_pos (half_pos hδ) (mul_pos hB hR)
  refine verticalWindowBound_of_block he hmeas hid.injective
    (window_log_dist hF hFi hid.injective hφ) (hA.comp hiter.measurable)
    (hiter.integrable_comp_of_integrable hint) hmean' heps hm' (mul_pos hC hB) hsmall ?_
  intro x y hxy
  have hbase : dist (f.symm x) (f.symm y) ≤
      R * dist (φ (f.symm x)) (φ (f.symm y)) := by
    have h := hp.dist_le_mul (φ (f.symm x)) (φ (f.symm y))
    rw [hid _, hid _] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  have hclose : dist (f.symm^[m] x) (f.symm^[m] y) < δ := by
    refine ((hback x y).trans (mul_le_mul_of_nonneg_left hbase hB.le)).trans_lt ?_
    rw [← mul_assoc]
    exact ((le_div_iff₀' (mul_pos hB hR)).mp hxy).trans_lt (half_lt_self hδ)
  have h := hstep _ _ hclose
  have hcancel : Function.LeftInverse (⇑f) (⇑f.symm) := f.apply_symm_apply
  rw [hcancel.iterate m x, hcancel.iterate m y] at h
  rcases h with hgraph | hproj
  · exact Or.inl hgraph
  · right
    rw [mul_assoc]
    exact hproj.trans (mul_le_mul_of_nonneg_left (hback x y) hC.le)

end InvariantGraphs
