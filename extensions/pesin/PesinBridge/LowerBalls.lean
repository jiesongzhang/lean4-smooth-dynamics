import PesinBridge.SmoothVolumeClass

/-!
# Uniform small-ball bounds on a compact Riemannian manifold

Bound the volume of each chart patch from above using its inverse coordinates.
Each small ball about a point in a smaller patch covers a Euclidean ball in
coordinates. Haar scaling gives a lower bound uniform on that patch.
-/

open Filter Topology MeasureTheory Metric Set Bundle Manifold Module
open scoped ContDiff Manifold NNReal MeasureTheory
open RenormalisationCLT.Manifold

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

private def BallBounds {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (k : ℕ) (D : Set X) : Prop :=
  μ D < ⊤ ∧ ∃ c R : ℝ, 0 < c ∧ 0 < R ∧
    ∀ x ∈ D, ∀ r : ℝ, 0 < r → r < R → c * r ^ k ≤ μ.real (ball x r)

private theorem BallBounds.global {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompactSpace X] {μ : Measure X} {k : ℕ}
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, BallBounds μ k U) : BallBounds μ k univ := by
  apply isCompact_univ.induction_on (p := BallBounds μ k)
  · exact ⟨by simp, 1, 1, zero_lt_one, zero_lt_one, fun _ hx => (notMem_empty _ hx).elim⟩
  · rintro S T hsub ⟨hf, c, R, hc, hR, hlow⟩
    exact ⟨(measure_mono hsub).trans_lt hf, c, R, hc, hR, fun x hx => hlow x (hsub hx)⟩
  · rintro S T ⟨hf, c, R, hc, hR, hlow⟩ ⟨hg, d, P, hd, hP, hhi⟩
    refine ⟨(measure_union_le S T).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩), min c d,
      min R P, lt_min hc hd, lt_min hR hP, ?_⟩
    rintro x (hx | hx) r hr hr'
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hr.le _)).trans
        (hlow x hx r hr (lt_min_iff.mp hr').1)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hr.le _)).trans
        (hhi x hx r hr (lt_min_iff.mp hr').2)
  · simpa only [nhdsWithin_univ] using fun x (_ : x ∈ (univ : Set X)) => h x

private theorem finite_image_patch {k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {g : E(k) → X} {J : ℝ≥0} {z : E(k)} {s : ℝ}
    (hg : LipschitzOnWith J g (ball z s)) :
    (μH[(k : ℝ)] : Measure X) (g '' ball z s) < ⊤ := by
  have hf : (μH[(k : ℝ)] : Measure E(k)) (ball z s) < ⊤ := by
    simpa only [finrank_euclideanSpace_fin] using
      (show (μH[finrank ℝ E(k)] : Measure E(k)) (ball z s) < ⊤ from measure_ball_lt_top)
  apply (hg.hausdorffMeasure_image_le (Nat.cast_nonneg k)).trans_lt
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hf

private theorem lower_of_ball_image {k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {c : X → E(k)} {K : ℝ≥0} {J r : ℝ} {y : X}
    (hK : 0 < (K : ℝ)) (hJ : 0 < J) (hr : 0 < r)
    (hf : (μH[(k : ℝ)] : Measure X) (ball y r) < ⊤)
    (hc : LipschitzOnWith K c (ball y r))
    (hsub : ball (c y) (r / J) ⊆ c '' ball y r) :
    ((μH[finrank ℝ E(k)] : Measure E(k)).real (ball 0 1) / J ^ k / (K : ℝ) ^ k) *
      r ^ k ≤ (μH[(k : ℝ)] : Measure X).real (ball y r) := by
  let ν := (μH[finrank ℝ E(k)] : Measure E(k))
  have hb : ν (ball (c y) (r / J)) ≤ (K : ENNReal) ^ k *
      (μH[(k : ℝ)] : Measure X) (ball y r) := by
    unfold ν
    rw [finrank_euclideanSpace_fin, ← ENNReal.rpow_natCast]
    exact (measure_mono hsub).trans (hc.hausdorffMeasure_image_le (Nat.cast_nonneg k))
  rw [ν.addHaar_ball_of_pos _ (div_pos hr hJ), finrank_euclideanSpace_fin] at hb
  have hl := ENNReal.toReal_mono
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hf).ne hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.coe_toReal, div_pow] at hl
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hK _), mul_comm _ ((K : ℝ) ^ k)]
  convert hl using 1
  · unfold ν
    rw [Measure.real_def]
    ring
  · rfl

/-- On a compact Riemannian manifold the Hausdorff volume is finite and
admits a uniform Euclidean lower bound on all sufficiently small balls. -/
theorem hausdorff_finite_and_lower_balls (k : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace E(k) M] [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M] :
    IsFiniteMeasure (μH[(k : ℝ)] : Measure M) ∧
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ (x : M) (r : ℝ), 0 < r → r < r₀ →
      c * r ^ (k : ℝ) ≤ (μH[(k : ℝ)] : Measure M).real (ball x r) := by
  suffices h : BallBounds (μH[(k : ℝ)] : Measure M) k univ by
    obtain ⟨hf, c, R, hc, hR, hlow⟩ := h
    refine ⟨⟨hf⟩, c, R, hc, hR, fun x r hr hr' => ?_⟩
    rw [Real.rpow_natCast]
    exact hlow x (mem_univ x) r hr hr'
  apply BallBounds.global
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg.continuous, hmetric⟩
  intro x
  let e := extChartAt I(k) x
  obtain ⟨K, hK, hf⟩ := eventually_norm_trivializationAt_lt E(k) (TangentSpace I(k)) x
  obtain ⟨J, hJ, hb⟩ := eventually_norm_mfderivWithin_symm_extChartAt_lt I(k) x
  rw [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ] at hb
  simp only [mfderivWithin_univ] at hb
  obtain ⟨s, hs, hsB⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (extChartAt_target_mem_nhds (I := I(k)) x) hb)
  have he : ContinuousAt e x := continuousAt_extChartAt x
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (chart_source_mem_nhds E(k) x) hf)
      (he (ball_mem_nhds (e x) (show 0 < s / 2 by positivity))))
  have hback : LipschitzOnWith ⟨J, hJ.le⟩ e.symm (ball (e x) s) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    exact dist_manifold_le_of_norm_mfderiv_ball (I := I(k)) (f := e.symm)
      (c := e x) (p := u) (q := v) (r := s) hJ.le hu hv
      ((contMDiffOn_extChartAt_symm x).mono fun _ hw => (hsB hw).1)
      (fun _ hw => (hsB hw).2.le)
  have hsrc {y} (hy : y ∈ ball x r) : y ∈ e.source := by
    rw [show e = extChartAt I(k) x from rfl, extChartAt_source]
    exact (hrB hy).1.1
  have hfinite : (μH[(k : ℝ)] : Measure M) (ball x r) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono _) (finite_image_patch hback)
    intro y hy
    exact ⟨e y, ball_subset_ball (show s / 2 ≤ s by linarith) (hrB hy).2, e.left_inv (hsrc hy)⟩
  have hforward : LipschitzOnWith ⟨K, hK.le⟩ e (ball x (r / 4)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hsmall : ball z (r / 2) ⊆ ball x r :=
      ball_subset_ball' (by linarith [mem_ball.mp hz])
    have hd : dist y z < r / 2 :=
      (dist_triangle_right y z x).trans_lt (by linarith [mem_ball.mp hy, mem_ball.mp hz])
    have hchart : ball z (r / 2) ⊆ (chartAt E(k) x).source :=
      fun _ hw => (hrB (hsmall hw)).1.1
    apply dist_coord_le_of_norm_mfderiv_ball hK hd (contMDiffOn_extChartAt.mono hchart)
    intro w hw
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (hchart hw)]
    exact (hrB (hsmall hw)).1.2.le
  let ν := (μH[finrank ℝ E(k)] : Measure E(k))
  have hunit : 0 < ν.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos ν _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨ball x (r / 8), ball_mem_nhds x (by positivity),
    (measure_mono (ball_subset_ball (by linarith))).trans_lt hfinite,
    ν.real (ball 0 1) / J ^ k / K ^ k, min (r / 8) (s / 2 * J), by positivity,
    lt_min (by positivity) (by positivity), ?_⟩
  intro y hy a ha ha'
  obtain ⟨ha₁, ha₂⟩ := lt_min_iff.mp ha'
  have hsmall : ball y a ⊆ ball x (r / 4) :=
    ball_subset_ball' (by linarith [mem_ball.mp hy])
  have hsmall' : ball y a ⊆ ball x r := hsmall.trans (ball_subset_ball (by linarith))
  refine lower_of_ball_image (K := ⟨K, hK.le⟩) hK hJ ha
    ((measure_mono hsmall').trans_lt hfinite) (hforward.mono hsmall) ?_
  have hy' := hsmall' (mem_ball_self ha)
  have hey : e y ∈ ball (e x) (s / 2) := (hrB hy').2
  have hinner : ball (e y) (a / J) ⊆ ball (e x) s :=
    ball_subset_ball' (by linarith [mem_ball.mp hey, (div_lt_iff₀ hJ).mpr ha₂])
  intro u hu
  refine ⟨e.symm u, mem_ball.mpr ?_, e.right_inv (hsB (hinner hu)).1⟩
  have hi := hback.dist_le_mul u (hinner hu) (e y)
    (ball_subset_ball (show s / 2 ≤ s by linarith) hey)
  rw [e.left_inv (hsrc hy')] at hi
  exact hi.trans_lt ((lt_div_iff₀' hJ).mp (mem_ball.mp hu))

end InvariantGraphs
