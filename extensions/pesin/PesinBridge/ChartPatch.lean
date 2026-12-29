import RenormalisationCLT.Manifold.ChartMetric
import PesinBridge.CompactBlock

/-!
# Compact coordinate patches of positive mass with null boundary

Shrink a Riemannian chart until the coordinate and inverse-coordinate
differentials have uniform bounds. Two-point distance estimates give
bi-Lipschitz control. A ball centered in the support has positive mass
at every scale, and at most countably many radii have positive sphere mass.
-/

open Filter Topology MeasureTheory Metric Set Bundle Manifold
open scoped ContDiff Manifold NNReal
open RenormalisationCLT.Manifold

namespace InvariantGraphs

/-- A closed ball of arbitrarily small positive radius at a support point
has positive mass and almost all of its points in its interior. -/
theorem exists_positive_ball_ae_interior {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [SFinite μ]
    {x : X} (hx : x ∈ μ.support) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Ioo 0 R, 0 < μ (closedBall x r) ∧
      ∀ᵐ y ∂μ, y ∈ closedBall x r → y ∈ interior (closedBall x r) := by
  have hc : {r : ℝ | 0 < μ (sphere x r)}.Countable := by
    refine Measure.countable_meas_pos_of_disjoint_iUnion
      (As := sphere x) (μ := μ) (fun _ => isClosed_sphere.measurableSet) ?_
    intro r s h
    exact disjoint_left.mpr fun y hr hs => h ((mem_sphere.mp hr).symm.trans (mem_sphere.mp hs))
  have hp : (volume : Measure ℝ) (Ioo 0 R \ {r | 0 < μ (sphere x r)}) ≠ 0 := by
    rw [measure_sdiff_null (hc.measure_zero volume), Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hR).ne'
  obtain ⟨r, hr, hnull⟩ := nonempty_of_measure_ne_zero hp
  have hzero : μ (sphere x r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnull)
  refine ⟨r, hr, (Measure.mem_support_iff_forall _).mp hx _ (closedBall_mem_nhds x hr.1), ?_⟩
  filter_upwards [show ∀ᵐ y ∂μ, y ∉ sphere x r from ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hzero)]
    with y hy hmem
  exact ball_subset_interior_closedBall (mem_ball.mpr
    ((mem_closedBall.mp hmem).lt_of_ne (fun he => hy (mem_sphere.mpr he))))

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

/-- A single coordinate map with two-sided Lipschitz bounds on an entire
compact patch. The selected probability need have neither a density nor
full support. -/
theorem exists_controlled_chart (k : ℕ) {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
    (μ : Measure M) [IsProbabilityMeasure μ] :
    ∃ (D : Set M) (c : M → E(k)) (K J : ℝ≥0),
      IsCompact D ∧ 0 < μ D ∧ (∀ᵐ x ∂μ, x ∈ D → x ∈ interior D) ∧
      LipschitzOnWith K c D ∧ (∀ x ∈ D, ∀ y ∈ D, dist x y ≤ J * dist (c x) (c y)) ∧
      ∀ x ∈ D, ContMDiffAt I(k) I(k) 1 c x ∧ Function.Injective (mfderiv I(k) I(k) c x) := by
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg.continuous, hmetric⟩
  obtain ⟨x, hx⟩ := (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).exists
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
      (he (ball_mem_nhds (e x) hs)))
  obtain ⟨a, ha, hp, hn⟩ := exists_positive_ball_ae_interior hx
    (show 0 < r / 4 by positivity)
  have hsub : closedBall x a ⊆ ball x r :=
    closedBall_subset_ball (by linarith [ha.2])
  have hsrc {y} (hy : y ∈ closedBall x a) : y ∈ e.source := by
    rw [show e = extChartAt I(k) x from rfl, extChartAt_source]
    exact (hrB (hsub hy)).1.1
  refine ⟨closedBall x a, e, ⟨K, hK.le⟩, ⟨J, hJ.le⟩, isCompact_closedBall _ _, hp, hn,
    ?_, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hsmall : ball z (r / 2) ⊆ ball x r := by
      intro w hw
      rw [mem_ball] at hw ⊢
      exact (dist_triangle w z x).trans_lt (by linarith [ha.2, mem_closedBall.mp hz])
    have hd : dist y z < r / 2 :=
      (dist_triangle_right y z x).trans_lt (by
        linarith [ha.2, mem_closedBall.mp hy, mem_closedBall.mp hz])
    have hchart : ball z (r / 2) ⊆ (chartAt E(k) x).source :=
      fun _ hw => (hrB (hsmall hw)).1.1
    apply dist_coord_le_of_norm_mfderiv_ball hK hd (contMDiffOn_extChartAt.mono hchart)
    intro w hw
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (hchart hw)]
    exact (hrB (hsmall hw)).1.2.le
  · intro y hy z hz
    have hh := dist_manifold_le_of_norm_mfderiv_ball (I := I(k)) (f := e.symm)
      (c := e x) (p := e y) (q := e z) (r := s)
      hJ.le (hrB (hsub hy)).2 (hrB (hsub hz)).2
      ((contMDiffOn_extChartAt_symm x).mono fun _ hw => (hsB hw).1)
      (fun _ hw => (hsB hw).2.le)
    rwa [e.left_inv (hsrc hy), e.left_inv (hsrc hz)] at hh
  · intro y hy
    exact ⟨contMDiffOn_extChartAt.contMDiffAt
      ((chartAt E(k) x).open_source.mem_nhds (hrB (hsub hy)).1.1),
      (isInvertible_mfderiv_extChartAt (hsrc hy)).injective⟩

end InvariantGraphs
