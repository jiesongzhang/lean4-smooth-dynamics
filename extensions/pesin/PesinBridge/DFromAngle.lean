import PesinBridge.DRegularity
import PesinBridge.DBox
import PesinBridge.DVerticalCharts

/-!
# The C² endpoint reduced to two estimates on strong arcs

The conclusions use no Ledrappier–Young identity. The assumptions on
the lifted dynamics require only C¹. The remaining geometric inputs
are stated in terms of actual local fiber charts, an invariant frame
and the slope estimates at visits to a positive-measure set.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory ENNReal NNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin SmoothDynamics.GraphDimension
open SmoothDynamics.GraphPacking

namespace InvariantGraphs

open DOscillation CenterProjective ExampleVertical ExampleProjective

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [CompactSpace M] [ConnectedSpace M] {α t a c : ℝ}
    [MetricSpace N] [ChartedSpace E(d) N] [IsManifold I(d) ∞ N] [RiemannianBundle R(d,N)]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
    {proj : N → M} {φ : M → N} {angle : M → M → ℝ}

omit [ChartedSpace E(k) M] [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [CompactSpace M] [ConnectedSpace M] in
theorem intrinsic_ball_properties (g : M ≃ M) (t : ℝ) (x : M) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (leafBall g t r x) ∧ x ∈ leafBall g t r x ∧
    leafBall g t r x ⊆ Metric.ball x r := by
  refine ⟨isPreconnected_of_forall x ?_,mem_leafBall_self hr,fun y hy => ?_⟩
  · intro y hy
    obtain ⟨D,hD,hc,hx,hy⟩ := leafBall_preconnected hy
    exact ⟨D,hD,hx,hy,hc⟩
  · rw [Metric.mem_ball,dist_comm]
    exact leafBall_dist_lt hy

set_option maxHeartbeats 2200000 in
theorem dimension_of_leaf_angle_limit (f : C1PlusHolderDiffeo I(k) M α) (F : N ≃ N)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M))
    (hF : ContMDiff I(d) I(d) 1 F) (hFi : ContMDiff I(d) I(d) 1 F.symm)
    (hp : ContMDiff I(d) I(k) 1 proj) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hc : 0 < c) (ha : c < a) (hcut : a - c < t)
    (hvert : ∀ᵐ x ∂μ, VerticalGrowth d k F proj (φ x) (a-c))
    (hang : ∀ x y, angle x y ≤ dist (φ x) (φ y)) (hdiag : ∀ x, 0 ≤ angle x x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (angleOsc
      (fun x r => leafBall f.toHomeomorph.toEquiv t r x) angle x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c / a))) :
    ENNReal.ofReal (k : ℝ) < lowerHD (μ.map φ) ∧
      ENNReal.ofReal ((k : ℝ) + c/a) ≤ lowerBoxDim (range φ) := by
  let B := fun x r => leafBall f.toHomeomorph.toEquiv t r x
  have hB : ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      IsPreconnected (B x r) ∧ x ∈ B x r ∧ B x r ⊆ Metric.ball x r :=
    .of_forall fun x => (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).mono
      fun _ hr => intrinsic_ball_properties _ _ _ hr
  have h₀ := sub_pos.mpr ((div_lt_one (hc.trans ha)).mpr ha)
  constructor
  · refine strict_gain_of_rough_C1 f F μ he ht hta hg hvol hF hFi hp hm hφ hid hcut hvert
      (sub_lt_self 1 (div_pos hc (hc.trans ha))) (Eventually.frequently ?_)
    apply ae_no_leafPowerAbove
    intro θ hθ
    filter_upwards [hlim,hB] with x hx hBx
    filter_upwards [hx.eventually_const_lt h₀,hx.eventually_lt_const hθ,
      hBx,Ioo_mem_nhdsGT zero_lt_one] with r hlo hhi hr hr'
    have hn : 0 ≤ angleOsc B angle x r :=
      Real.sSup_nonneg' ⟨angle x x,mem_image_of_mem _ hr.2.1,hdiag x⟩
    have hpos : 0 < angleOsc B angle x r := by
      refine lt_of_le_of_ne hn ?_
      intro h
      change 0 < Real.log (angleOsc B angle x r) / Real.log r at hlo
      rw [← h,Real.log_zero,zero_div] at hlo
      exact lt_irrefl _ hlo
    have hl : r ^ θ < angleOsc B angle x r := by
      rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hr'.1 _) hpos,Real.log_rpow hr'.1]
      exact (div_lt_iff_of_neg (Real.log_neg hr'.1 hr'.2)).mp hhi
    obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := exists_lt_of_lt_csSup
      (Set.Nonempty.image (angle x) ⟨x,hr.2.1⟩) hl
    exact ⟨y,hy,h.trans_le (hang x y)⟩
  · obtain ⟨g,hg',hmet⟩ := (inferInstance :
      IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
    let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g,hg'.continuous,hmet⟩
    obtain ⟨G,hG,hmet'⟩ := (inferInstance :
      IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
    let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G,hG.continuous,hmet'⟩
    obtain ⟨_,hlip⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff proj hp
    exact box_of_angle_limit hm hlip hid hvol hB hang hc ha hdiag hlim

end InvariantGraphs
