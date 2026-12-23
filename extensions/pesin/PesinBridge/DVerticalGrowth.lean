import PesinBridge.DVertical

/-!
# Operator growth and individual vertical rates for C¹ window tracking

Vertical growth is an asymptotic upper bound on the norm of a restricted
derivative. There is no need to choose a measurable frame along the graph.
A finite orthonormal basis at each point suffices when individual rates are
available.
-/

open Filter MeasureTheory Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [RiemannianBundle R(d,N)] {proj : N → M} {φ : M → N}
  {F : N ≃ N} {z : N} {b u e : ℝ}

/-- Norm of the ambient derivative restricted at its source to the
vertical subspace. -/
noncomputable def verticalOpNorm (d k : ℕ) {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
    [RiemannianBundle R(d,N)] (F : N ≃ N) (proj : N → M) (z : N) (m : ℕ) : ℝ :=
  ‖(mfderiv I(d) I(d) (F^[m]) z).domRestrict
    (LinearMap.ker (mfderiv I(d) I(k) proj z).toLinearMap)‖

/-- The exponential upper growth bound, including the zero operator. -/
def VerticalGrowth (d k : ℕ) {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
    [RiemannianBundle R(d,N)] (F : N ≃ N) (proj : N → M) (z : N) (b : ℝ) : Prop :=
  ∀ s : ℝ, b < s → ∀ᶠ m : ℕ in atTop,
    verticalOpNorm d k F proj z m ≤ Real.exp ((m : ℝ) * s)

theorem VerticalGrowth.of_rate {q : ℝ}
    (h : HasRate (verticalOpNorm d k F proj z) q) (hq : q ≤ b) :
    VerticalGrowth d k F proj z b := by
  intro s hs
  filter_upwards [h.1, h.tendsto_log_div.eventually_lt_const (hq.trans_lt hs),
    eventually_gt_atTop 0] with m hp hm hm'
  rw [mul_comm]
  exact (Real.log_le_iff_le_exp hp).mp ((div_lt_iff₀ (Nat.cast_pos.mpr hm')).mp hm).le

theorem VerticalGrowth.bound (h : VerticalGrowth d k F proj z b) {s : ℝ} (hs : b < s) :
    ∀ᶠ m : ℕ in atTop, ∀ v : TangentSpace I(d) z,
      mfderiv I(d) I(k) proj z v = 0 →
      ‖mfderiv I(d) I(d) (F^[m]) z v‖ ≤ Real.exp ((m : ℝ) * s) * ‖v‖ := by
  let V := LinearMap.ker (mfderiv I(d) I(k) proj z).toLinearMap
  filter_upwards [h s hs] with m hm v hv
  let T := (mfderiv I(d) I(d) (F^[m]) z).domRestrict V
  exact (T.le_opNorm (⟨v,hv⟩ : V)).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg v))

theorem VerticalGrowth.of_individual
    (h : ∀ v : TangentSpace I(d) z, mfderiv I(d) I(k) proj z v = 0 → v ≠ 0 →
      ∃ q ≤ b, HasRate (tangentNorm d F z v) q) : VerticalGrowth d k F proj z b := by
  intro s hs
  let V := LinearMap.ker (mfderiv I(d) I(k) proj z).toLinearMap
  let T := fun m : ℕ => (mfderiv I(d) I(d) (F^[m]) z).domRestrict V
  have hV (v : V) (hv : v ≠ 0) : ∃ q ≤ b, HasRate (fun m => ‖T m v‖) q :=
    h v v.property (mt Submodule.coe_eq_zero.mp hv)
  filter_upwards [eventually_norm_le_exp_of_rates (fun m => (T m).toLinearMap) hs hV]
    with m hm
  exact (T m).opNorm_le_bound (Real.exp_pos _).le hm

variable [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]

set_option maxHeartbeats 1000000 in
theorem verticalWindowBound_of_C1_growth (f : M ≃ M) (F : N ≃ N)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (hi : ContMDiff I(k) I(k) 1 f.symm)
    (hF : ContMDiff I(d) I(d) 1 F) (hFi : ContMDiff I(d) I(d) 1 F.symm)
    (hp : ContMDiff I(d) I(k) 1 proj) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hvert : ∀ᵐ x ∂μ, VerticalGrowth d k F proj (φ x) b)
    (hu : max 0 b < u) (heps : 0 < e) : VerticalWindowBound μ f φ u e :=
  verticalWindowBound_of_C1 f F μ he hi hF hFi hp hm hφ hid
    (fun _ hs => hvert.mono fun _ hx => hx.bound hs) hu heps

end InvariantGraphs
