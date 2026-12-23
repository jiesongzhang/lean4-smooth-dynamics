import PesinBridge.ChartPairs
import PesinBridge.CollarPatch

/-!
# A return block in one chart at a common physical scale

A countable cover chooses a single chart, a bound on the frame distortion,
and a lower bound on the prescribed measurable radius. The gap between
the inner and enlarged collars then gives room for a uniform closed ball.
-/

open Set Metric Bundle MeasureTheory Manifold
open scoped ContDiff Manifold NNReal
open RenormalisationCLT.Pesin

namespace SmoothDynamics.Pesin.GapLinearData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {d du ds : ℕ} {σ a ε : ℝ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
    (C.coordinates.matrixDerivative J T) σ a ε du ds)

set_option maxHeartbeats 900000 in
/-- Select a positive-mass block where all anchors fit in a common chart. -/
theorem exists_return_scale [IsProbabilityMeasure μ] {ρ : M → ℝ}
    (hρ : Measurable ρ) (hr : ∀ x, 0 < ρ x) :
    ∃ (j : Fin C.N) (r η B : ℝ) (U : Set M),
      0 < η ∧ 0 < B ∧ MeasurableSet U ∧ 0 < μ U ∧
      (∀ x ∈ U, x ∈ D.data.reg ∧ C.pick x = j ∧ D.data.K x ≤ B ∧
        η ≤ ρ x ∧ closedBall x η ⊆ closedBall (C.centre j) r) ∧
      ∃ K J : ℝ≥0, 0 < r ∧ C.inner j < r ∧ r < C.outer j ∧
        let e := extChartAt I (C.centre j)
        let F := closedBall (C.centre j) r
        F ⊆ e.source ∧ LipschitzOnWith K e F ∧
        (∀ x ∈ F, ∀ y ∈ F, dist x y ≤ J * dist (e x) (e y)) ∧
        ∀ x ∈ F, ContMDiffAt I 𝓘(ℝ,E) 1 e x ∧ Function.Injective (mfderiv I 𝓘(ℝ,E) e x) := by
  let W (i : Fin C.N × ℕ × {q : ℚ // 0 < (q : ℝ)}) :=
    D.data.reg ∩ C.pick ⁻¹' {i.1} ∩ {x | D.data.K x ≤ (i.2.1 : ℝ)} ∩ {x | (i.2.2.val : ℝ) ≤ ρ x}
  have hm (i) : MeasurableSet (W i) :=
    ((D.data.measurableSet_reg.inter (C.measurable_pick (measurableSet_singleton _))).inter
      (measurableSet_le D.data.measurable_K measurable_const)).inter
      (measurableSet_le measurable_const hρ)
  have hcov : D.data.reg ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (D.data.K x)
    obtain ⟨q,hq,hqr⟩ := exists_rat_btwn (hr x)
    exact mem_iUnion.mpr ⟨(C.pick x, N, ⟨q,hq⟩), ⟨⟨hx,rfl⟩,hN.le⟩,hqr.le⟩
  have hp : ∃ i, 0 < μ (W i) := by
    by_contra! hz
    have h0 := measure_mono_null hcov (measure_iUnion_null (fun i => nonpos_iff_eq_zero.mp (hz i)))
    have he := measure_union_null h0 D.data.measure_reg_compl
    rw [union_compl_self, measure_univ] at he
    exact one_ne_zero he
  obtain ⟨⟨j,N,q⟩, hU⟩ := hp
  obtain ⟨r, K, J, hi, ho, hp⟩ := C.exists_collar_patch j
  let η := min (q.val : ℝ) (r - C.inner j)
  have hη : 0 < η := lt_min q.property (sub_pos.mpr hi)
  have hpoint {x : M} (h : C.pick x = j) : dist x (C.centre j) < C.inner j := by
    have h₀ := C.pick_mem x
    rw [h] at h₀
    exact mem_ball.mp h₀
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hU.ne'
  have hN : 0 < (N : ℝ) := (zero_lt_one.trans_le (D.data.one_le_K x)).trans_le hx.1.2
  have hrpos : 0 < r := dist_nonneg.trans_lt ((hpoint (x := x) hx.1.1.2).trans hi)
  refine ⟨j, r, η, N, W (j,N,q), hη, hN, hm _, hU, ?_, K, J, hrpos, hi, ho, hp⟩
  rintro y ⟨⟨⟨hy, he⟩, hK⟩, hq⟩
  refine ⟨hy, he, hK, (min_le_left _ _).trans hq, ?_⟩
  intro z hz
  have hdist : dist z y ≤ η := mem_closedBall.mp hz
  have hem := hpoint (x := y) he
  exact mem_closedBall.mpr ((dist_triangle z y _).trans ((add_le_add hdist hem.le).trans
    (le_sub_iff_add_le.mp (min_le_right _ _))))

end SmoothDynamics.Pesin.GapLinearData
