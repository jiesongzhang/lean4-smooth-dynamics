import PesinBridge.ChartPatch
import PesinBridge.FlatCoordinates

/-!
# Positive chart densities and the Hausdorff measure class

Bi-Lipschitz coordinates preserve Hausdorff null sets in both directions.
A positive measurable density in each coordinate patch therefore suffices for
equivalence of the global measures. On a Riemannian manifold the metric bounds
follow by shrinking the chart domains.
-/

open Filter Topology MeasureTheory Metric Set Bundle Manifold Module
open scoped ContDiff Manifold NNReal MeasureTheory
open RenormalisationCLT.Manifold

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

/-- A measure having strictly positive local densities in bi-Lipschitz
coordinates. Measurability of the densities suffices. -/
def PositiveChartVolume {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (k : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Set X) (c : X → E(k)) (K J : ℝ≥0) (d : E(k) → ℝ≥0),
    IsOpen U ∧ x ∈ U ∧ LipschitzOnWith K c U ∧
    (∀ y ∈ U, ∀ z ∈ U, dist y z ≤ J * dist (c y) (c z)) ∧
    Measurable d ∧ (∀ z ∈ c '' U, 0 < d z) ∧
    (μ.restrict U).map c =
      ((μH[finrank ℝ E(k)] : Measure E(k)).restrict (c '' U)).withDensity
        (fun z => (d z : ENNReal))

namespace PositiveChartVolume

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} {k : ℕ}

private theorem local_null_iff (h : PositiveChartVolume μ k) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ S ⊆ U, MeasurableSet S →
      (μ S = 0 ↔ (μH[(k : ℝ)] : Measure X) S = 0) := by
  obtain ⟨U, c, K, J, d, hU, hx, hK, hJ, hd, hp, he⟩ := h x
  refine ⟨U, hU, hx, ?_⟩
  intro S hSU hS
  have hi : InjOn c U := by
    intro a ha b hb hab
    have hh := hJ a ha b hb
    rw [hab, dist_self, mul_zero] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  have hcU := hU.measurableSet.image_of_continuousOn_injOn hK.continuousOn hi
  have hcS := hS.image_of_continuousOn_injOn (hK.continuousOn.mono hSU) (hi.mono hSU)
  have hmap : (μ.restrict U).map c (c '' S) = μ S := by
    rw [Measure.map_apply_of_aemeasurable (hK.continuousOn.aemeasurable hU.measurableSet) hcS,
      Measure.restrict_apply' hU.measurableSet, hi.preimage_image_inter hSU]
  rw [← hmap, he, finrank_euclideanSpace_fin]
  let ν := (μH[(k : ℝ)] : Measure E(k)).restrict (c '' U)
  have hν : ν ≪ ν.withDensity (fun z => (d z : ENNReal)) := by
    apply withDensity_absolutelyContinuous' hd.coe_nnreal_ennreal.aemeasurable
    filter_upwards [ae_restrict_mem hcU] with z hz
    exact (ENNReal.coe_pos.mpr (hp z hz)).ne'
  have heq : ν (c '' S) = (μH[(k : ℝ)] : Measure E(k)) (c '' S) := by
    unfold ν
    rw [Measure.restrict_apply hcS, inter_eq_left.mpr (image_mono hSU)]
  constructor
  · intro hm
    have hz := hν hm
    rw [heq] at hz
    let : Nonempty X := ⟨x⟩
    let g := Function.invFunOn c U
    have hg : LeftInvOn g c U := hi.leftInvOn_invFunOn
    have hl : LipschitzOnWith J g (c '' S) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hg (hSU ha), hg (hSU hb)]
      exact hJ a (hSU ha) b (hSU hb)
    have hbound := hl.hausdorffMeasure_image_le (Nat.cast_nonneg k)
    rw [hz, mul_zero] at hbound
    have hs : S ⊆ g '' (c '' S) := fun a ha => ⟨c a, mem_image_of_mem c ha, hg (hSU ha)⟩
    exact measure_mono_null hs (nonpos_iff_eq_zero.mp hbound)
  · intro hz
    apply withDensity_absolutelyContinuous ν
    rw [heq]
    have hbound := (hK.mono hSU).hausdorffMeasure_image_le (Nat.cast_nonneg k)
    rw [hz, mul_zero] at hbound
    exact nonpos_iff_eq_zero.mp hbound

omit [BorelSpace X] in
private theorem null_of_locally_null {S : Set X}
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ μ (S ∩ U) = 0) : μ S = 0 := by
  choose U ho hx hz using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  have hsub : S ⊆ ⋃ x ∈ s, S ∩ U x := by
    intro y hy
    obtain ⟨x, hxs, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact mem_iUnion₂.mpr ⟨x, hxs, hy, hxy⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff s.countable_toSet).mpr (fun x _ => hz x))

/-- A positive chart density gives precisely the Hausdorff measure class. -/
theorem measureClass (h : PositiveChartVolume μ k) :
    μ ≪ (μH[(k : ℝ)] : Measure X) ∧ (μH[(k : ℝ)] : Measure X) ≪ μ := by
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun S hS hz => null_of_locally_null fun x => ?_
    obtain ⟨U, ho, hx, hiff⟩ := h.local_null_iff x
    exact ⟨U, ho, hx, (hiff _ inter_subset_right (hS.inter ho.measurableSet)).mpr
      (measure_mono_null inter_subset_left hz)⟩
  · refine Measure.AbsolutelyContinuous.mk fun S hS hz => null_of_locally_null fun x => ?_
    obtain ⟨U, ho, hx, hiff⟩ := h.local_null_iff x
    exact ⟨U, ho, hx, (hiff _ inter_subset_right (hS.inter ho.measurableSet)).mp
      (measure_mono_null inter_subset_left hz)⟩

/-- For Riemannian manifolds it suffices to give a density formula on one
neighbourhood in the preferred chart at each point. -/
theorem of_extChartAt {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
    (μ : Measure M)
    (hvol : ∀ x : M, let e := extChartAt I(k) x
      ∃ (V : Set M) (d : E(k) → ℝ≥0),
        IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧ Measurable d ∧ (∀ z ∈ e '' V, 0 < d z) ∧
        (μ.restrict V).map e =
          ((μH[finrank ℝ E(k)] : Measure E(k)).restrict (e '' V)).withDensity
            (fun z => (d z : ENNReal))) :
    PositiveChartVolume μ k := by
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg.continuous, hmetric⟩
  intro x
  let e := extChartAt I(k) x
  obtain ⟨V, d, hV, hx, hsrc, hd, hp, heq⟩ := hvol x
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
  let U := ball x (r / 4) ∩ V
  have hU : IsOpen U := isOpen_ball.inter hV
  have hUV : U ⊆ V := inter_subset_right
  have hsub : U ⊆ ball x r :=
    inter_subset_left.trans (ball_subset_ball (by linarith))
  refine ⟨U, e, ⟨K, hK.le⟩, ⟨J, hJ.le⟩, d, hU,
    ⟨mem_ball_self (by positivity), hx⟩, ?_, ?_, hd, fun z hz => hp z (image_mono hUV hz), ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hsmall : ball z (r / 2) ⊆ ball x r := by
      intro w hw
      rw [mem_ball] at hw ⊢
      exact (dist_triangle w z x).trans_lt (by linarith [mem_ball.mp hz.1])
    have hdist : dist y z < r / 2 :=
      (dist_triangle_right y z x).trans_lt (by linarith [mem_ball.mp hy.1, mem_ball.mp hz.1])
    have hchart : ball z (r / 2) ⊆ (chartAt E(k) x).source :=
      fun _ hw => (hrB (hsmall hw)).1.1
    apply dist_coord_le_of_norm_mfderiv_ball hK hdist (contMDiffOn_extChartAt.mono hchart)
    intro w hw
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (hchart hw)]
    exact (hrB (hsmall hw)).1.2.le
  · intro y hy z hz
    have hh := dist_manifold_le_of_norm_mfderiv_ball (I := I(k)) (f := e.symm)
      (c := e x) (p := e y) (q := e z) (r := s)
      hJ.le (hrB (hsub hy)).2 (hrB (hsub hz)).2
      ((contMDiffOn_extChartAt_symm x).mono fun _ hw => (hsB hw).1)
      (fun _ hw => (hsB hw).2.le)
    rwa [e.left_inv (hsrc hy.2), e.left_inv (hsrc hz.2)] at hh
  · have hc : ContinuousOn e V := (continuousOn_extChartAt x).mono hsrc
    have hi : InjOn e V := e.injOn.mono hsrc
    have hmeas : MeasurableSet (e '' U) :=
      hU.measurableSet.image_of_continuousOn_injOn (hc.mono hUV) (hi.mono hUV)
    have h := congrArg (fun ν : Measure E(k) => ν.restrict (e '' U)) heq
    rw [Measure.restrict_map_of_aemeasurable (hc.aemeasurable hV.measurableSet) hmeas,
      Measure.restrict_restrict' hV.measurableSet, hi.preimage_image_inter hUV,
      restrict_withDensity hmeas, Measure.restrict_restrict_of_subset (image_mono hUV)] at h
    exact h

end PositiveChartVolume

end InvariantGraphs
