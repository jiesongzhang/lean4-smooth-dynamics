import RenormalisationCLT.Pesin.Unstable.PesinTheorem
import SmoothDynamics.FastLeaves

/-!
# The entire first spectral gap

Castro's global unstable set uses a strict threshold of zero. His compact-block
estimate has rate λ/2. Using the chart growth test at arbitrarily small
precisions we identify the very same immersed leaf for **all** 0 ≤ τ < λ
on one common conull set. λ denotes the smallest positive exponent here.
-/

open Filter Topology Set Metric Bundle Manifold MeasureTheory
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin
open FastLeaves

section Metric

variable {X : Type*} [MetricSpace X]

theorem leaf_zero (T : X ≃ₜ X) (x : X) :
    leaf T.toEquiv 0 x = globalUnstable T x := by
  ext y
  rw [mem_iff_exp_bound]
  constructor
  · rintro ⟨c, hc, K, _, h⟩
    refine ⟨c / 2, by positivity, ?_⟩
    filter_upwards [h, RenormalisationCLT.PesinUnstable.eventually_mul_exp_le (C := K) hc]
      with n hn hb
    simp only [← neg_mul] at hb
    exact hn.trans hb
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, 1, zero_le_one, h.mono (fun _ hn => by rw [one_mul]; exact hn)⟩

private theorem past_iff {T : X ≃ X} {τ : ℝ} {x y : X} (n : ℕ) :
    T.symm^[n] y ∈ leaf T τ (T.symm^[n] x) ↔ y ∈ leaf T τ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mem_symm_apply_iff]
    exact ih
end Metric

section Charts
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {T : M ≃ₜ M}
  {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- An admissible slow decay test can be upgraded to any fast rate below
the logarithm of the expansion after subtracting the perturbation. -/
private theorem improve (C : LyapunovCharts T μ lam δ du ds) {x : M}
    (hx : x ∈ C.reg) {p : Coord du ds} {γ α τ : ℝ}
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (ha : τ < α - δ)
    (hs : Real.exp δ + δ < Real.exp γ)
    (hu : Real.exp (γ - (lam - δ)) + δ * Real.exp (-γ) < 1)
    (hgap : Real.exp δ + 3 * δ < Real.exp (lam - δ))
    (hf : Real.exp α < Real.exp (lam - δ) - δ)
    (hp : ‖p‖ < Real.exp (-δ) * C.rad x) (hg : p ∈ C.chartUnstableAtRate x γ) :
    C.chart x p ∈ leaf T.toEquiv τ x := by
  obtain ⟨_, _, _, hall⟩ := exists_chartUnstableAtRate_graph C hδ γ hs hu hgap
  obtain ⟨_, _, _, _, _, _, hcon⟩ := hall x hx
  have hz : 0 ∈ C.chartUnstableAtRate x γ := ⟨0, fun n => by rw [bwd_zero_of_chart]; simp⟩
  have hbound (n : ℕ) : ‖C.bwd x n p‖ ≤ ‖p‖ * Real.exp (-α * n) := by
    have hc := hcon p hg 0 hz n
    rw [bwd_zero_of_chart, sub_zero, sub_zero] at hc
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hc
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hf.le n
  exact mem_iff_exp_bound.mpr ⟨α - δ, ha, (C.rad x)⁻¹ * ‖p‖,
    mul_nonneg (inv_nonneg.mpr (C.rad_pos _ hx).le) (norm_nonneg _),
    Eventually.of_forall (C.backward_dist_le_of_bwd_decay hx p hδ (by linarith) hp hbound)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [hRiem : IsRiemannianManifold I M]

include hRiem in
theorem leaf_eq_of_fine_charts (d : ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (ht : Tendsto d atTop (𝓝 0)) (C : ∀ i, LyapunovCharts T μ lam (d i) du ds)
    {x : M} (hx : ∀ i, x ∈ (C i).reg) {τ : ℝ} (hτ : 0 ≤ τ) (hl : τ < lam) :
    leaf T.toEquiv τ x = globalUnstable T x := by
  refine Subset.antisymm (by rw [← leaf_zero]; exact leaf_antitone hτ) ?_
  rintro y ⟨c, hc, hdec⟩
  obtain ⟨γ, hg, hg'⟩ := exists_between (lt_min hc (hτ.trans_lt hl))
  obtain ⟨hgc, hgl⟩ := lt_min_iff.mp hg'
  obtain ⟨α, ha, ha'⟩ := exists_between hl
  have hs : ∀ᶠ t : ℝ in 𝓝 0, Real.exp t + t < Real.exp γ :=
    (Real.continuous_exp.continuousAt.add continuousAt_id).eventually_lt_const
      (by simpa using Real.one_lt_exp_iff.mpr hg)
  have hu : ∀ᶠ t : ℝ in 𝓝 0, Real.exp (γ - (lam - t)) + t * Real.exp (-γ) < 1 := by
    have h : ContinuousAt (fun t : ℝ => Real.exp (γ - (lam - t)) + t * Real.exp (-γ)) 0 := by
      fun_prop
    exact h.eventually_lt_const (by simpa using Real.exp_lt_one_iff.mpr (sub_neg.mpr hgl))
  have hgap : ∀ᶠ t : ℝ in 𝓝 0, Real.exp t + 3 * t < Real.exp (lam - t) := by
    have h : ContinuousAt (fun t : ℝ => Real.exp t + 3 * t) 0 := by fun_prop
    have h' : ContinuousAt (fun t : ℝ => Real.exp (lam - t)) 0 := by fun_prop
    exact h.eventually_lt h' (by simpa using Real.one_lt_exp_iff.mpr (hτ.trans_lt hl))
  have hf : ∀ᶠ t : ℝ in 𝓝 0, Real.exp α < Real.exp (lam - t) - t := by
    have h : ContinuousAt (fun t : ℝ => Real.exp (lam - t) - t) 0 := by fun_prop
    exact continuousAt_const.eventually_lt h (by simpa using Real.exp_lt_exp.mpr ha')
  have small : ∀ᶠ t : ℝ in 𝓝 0, t < min (c / 2) (min (c - γ) (α - τ)) :=
    Iio_mem_nhds (lt_min (by positivity) (lt_min (sub_pos.mpr hgc) (sub_pos.mpr ha)))
  obtain ⟨i, hs', hu', hgap', hf', hi⟩ :=
    (ht.eventually (hs.and (hu.and (hgap.and (hf.and small))))).exists
  rw [lt_min_iff, lt_min_iff] at hi
  obtain ⟨N, p, hp, hgrow, heq⟩ := chart_coordinate_backward_growth
    (I := I) (C i) (y := y) (c := c) (γ := γ) (Real.exp_pos (-(d i)))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hd i).le)) (hd i).le (by linarith)
    (by linarith) (hx i) (hdec.mono fun _ hn => by simpa only [neg_mul] using hn)
  have hm := improve (C i) ((C i).symm_iterate_mem_reg (hx i) N) (hd i).le hτ
    (α := α) (by linarith) hs' hu' hgap' hf' (mem_ball_zero_iff.mp hp) hgrow
  rw [heq] at hm
  exact (past_iff (T := T.toEquiv) N).mp hm
end Charts

section Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Every cutoff strictly below the smallest positive exponent sees the
same immersed leaf. The exceptional set does not depend on the cutoff. -/
theorem first_gap {β lam : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic T μ)
    (hl : IsSmallestPositiveExponent I T μ lam) :
    ∃ L : M → ImmersedLeaf I M β, ∀ᵐ x ∂μ, (L x).center = x ∧
      ∀ τ : ℝ, 0 ≤ τ → τ < lam → leaf T.toHomeomorph.toEquiv τ x = range (L x).param := by
  obtain ⟨L, hL, _⟩ := pesin_unstable T μ he.toMeasurePreserving he lam hl
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g, hg.continuous, hmetric⟩
  obtain ⟨du, ds, _, _, d₀, hd₀, h⟩ :=
    exists_lyapunovCharts_of_smallestPositiveExponent T μ he.toMeasurePreserving he lam hl
  let d (i : ℕ) := d₀ / ((i : ℝ) + 2)
  have hp (i : ℕ) : 0 < d i := div_pos hd₀ (by positivity)
  have ht : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let C (i : ℕ) := (h (d i) ⟨hp i, div_lt_self hd₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩).some
  have hr : ∀ᵐ x ∂μ, ∀ i, x ∈ (C i).reg :=
    ae_all_iff.mpr fun i => ae_iff.mpr (C i).measure_reg_compl
  refine ⟨L, ?_⟩
  filter_upwards [hL, hr] with x hx hx'
  exact ⟨hx.1, fun _ hlo hhi => (leaf_eq_of_fine_charts (I := I) d hp ht C hx' hlo hhi).trans hx.2.symm⟩
end Manifold

end SmoothDynamics.Pesin
