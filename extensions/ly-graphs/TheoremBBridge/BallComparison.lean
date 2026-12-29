import TheoremBBridge.CountingIncidence
import TheoremBBridge.AmbientPointwise

/-!
# Comparing balls at fixed multiples of a radius

Cover the normalized displacement in a finite-dimensional embedding
by finitely many small balls. Each fixed piece has the property that
centers sharing a point are close. This gives only a polynomial loss
in the time index for an arbitrary sequence of radii, with no doubling
assumption on the measure.
-/

open MeasureTheory Filter Metric Set
open SmoothDynamics.GrowthTransport SmoothDynamics.LocalDimension
open SmoothDynamics.EntropyDimension LedrappierYoung
open scoped Topology ENNReal NNReal

namespace InvariantGraphs.TwoSided.Counting

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r : ℕ → ℝ} {m : ℕ} {f : X → Fin m → ℝ} {K J : ℝ≥0}

private theorem piece_bound {R : ℕ → X → Set X}
    (hR : ∀ n, MeasurableSet {t : X × X | t.2 ∈ R n t.1})
    (hover : ∀ n x y z, y ∈ R n x → y ∈ R n z → dist z x < r n) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, μ.real (R n x) ≤ loss n * μ.real (ball x (r n)) := by
  have hm (n : ℕ) : Measurable fun x => μ.real (ball x (r n)) :=
    (measurable_measure_prodMk_left (ν := μ)
      (show MeasurableSet {t : X × X | dist t.2 t.1 < r n} from
        measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)).ennreal_toReal
  suffices ∀ᵐ x ∂μ, x ∈ (univ : Set X) → ∀ᶠ n in atTop,
      1 * μ.real (R n x) ≤ loss n * μ.real (ball x (r n)) by simpa using this
  refine ae_weighted (w := fun _ _ => 1) MeasurableSet.univ hR (fun _ => measurable_const) hm
    (fun _ _ => measureReal_nonneg) (.of_forall ?_)
  intro n x _ y hy
  rw [setLIntegral_const, ENNReal.ofReal_one, one_mul, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact measure_mono fun z hz => hover _ _ _ _ hy hz.2

theorem ae_ball_comparison (hl : LipschitzWith K f) (hj : AntilipschitzWith J f)
    {b : ℝ} (hr : ∀ n, 0 < r n) :
    ∃ C > (0 : ℝ), ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      μ.real (ball x (b * r n)) ≤ C * loss n * μ.real (ball x (r n)) := by
  classical
  let δ : ℝ := 1 / (2 * (J + 1 : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t, _, ht, hc⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) (K * b)).finite_cover_balls hδ
  let := ht.fintype
  let R (i : t) (n : ℕ) (x : X) :=
    {y : X | dist (f y - f x) (r n • i.val) < δ * r n}
  have hm (i : t) (n) : MeasurableSet {p : X × X | p.2 ∈ R i n p.1} :=
    measurableSet_lt (((hl.continuous.measurable.comp measurable_snd).sub
      (hl.continuous.measurable.comp measurable_fst)).dist measurable_const) measurable_const
  have ho (i : t) (n) (x y z) (h : y ∈ R i n x) (h' : y ∈ R i n z) : dist z x < r n := by
    have hd : dist (f y - f x) (f y - f z) < δ * r n + δ * r n :=
      lt_of_le_of_lt (dist_triangle_right _ _ _) (add_lt_add h h')
    rw [dist_sub_left, dist_comm] at hd
    refine (hj.le_mul_dist z x).trans_lt ?_
    calc
      _ ≤ ((J : ℝ) + 1) * dist (f z) (f x) :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ((J : ℝ) + 1) * (δ * r n + δ * r n) := by gcongr
      _ = r n := by unfold δ; field_simp; ring
  have hcov (n) (x : X) : ball x (b * r n) ⊆ ⋃ i : t, R i n x := by
    intro y hy
    have hy' : (r n)⁻¹ • (f y - f x) ∈ closedBall (0 : Fin m → ℝ) (K * b) := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hr n)), inv_mul_le_iff₀ (hr n), ← dist_eq_norm]
      exact (hl.dist_le_mul_of_le (mem_ball.mp hy).le).trans_eq (by ring)
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp (hc hy')
    refine mem_iUnion_of_mem (⟨i,hi⟩ : t) ?_
    have h := mul_lt_mul_of_pos_left (mem_ball.mp hp) (norm_pos_iff.mpr (hr n).ne')
    rw [← dist_smul₀, smul_inv_smul₀ (hr n).ne', Real.norm_eq_abs, abs_of_pos (hr n),
      mul_comm _ δ] at h
    exact h
  refine ⟨Fintype.card t + 1, by positivity, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i => piece_bound (μ := μ) (hm i) (ho i)] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn
  refine (measureReal_mono (hcov n x)).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  apply (Finset.sum_le_sum (fun i _ => hn i)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (loss_pos n).le)
    measureReal_nonneg

end InvariantGraphs.TwoSided.Counting
