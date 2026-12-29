import RenormalisationCLT.Pesin.Charts.AtlasBounds

/-!
# A single ordinary chart on a thickened inner collar

Enlarging all inner collars strictly inside their outer radii preserves
the original chart selection. A uniform radius for the local inverse
therefore applies on the enlarged patch. Pairs of distant chart points
are handled by the diameter bound for the compact patch.
-/

open Set Metric Bundle MeasureTheory Manifold
open scoped ContDiff Manifold NNReal

namespace RenormalisationCLT.Pesin.CollaredTangentAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [MeasurableSpace M] {μ : Measure M} (C : CollaredTangentAtlas I μ)

set_option maxHeartbeats 700000 in
/-- A larger closed collar on which one base chart is bi-Lipschitz with
injective derivative everywhere. Every center selecting this chart is
strictly inside the patch. -/
theorem exists_collar_patch (i : Fin C.N) :
    ∃ (r : ℝ) (K J : ℝ≥0), C.inner i < r ∧ r < C.outer i ∧
      let e := extChartAt I (C.centre i)
      let D := closedBall (C.centre i) r
      D ⊆ e.source ∧ LipschitzOnWith K e D ∧
      (∀ x ∈ D, ∀ y ∈ D, dist x y ≤ J * dist (e x) (e y)) ∧
      ∀ x ∈ D, ContMDiffAt I 𝓘(ℝ,E) 1 e x ∧
        Function.Injective (mfderiv I 𝓘(ℝ,E) e x) := by
  choose t ht houter using fun i => exists_between (C.inner_lt_outer i)
  let C' : CollaredTangentAtlas I μ := {
    C with
    inner := t
    inner_lt_outer := houter
    pick_mem := fun x => ball_subset_ball (ht _).le (C.pick_mem x)
  }
  let e := extChartAt I (C.centre i)
  let D := closedBall (C.centre i) (t i)
  have hsrc : D ⊆ e.source :=
    (closedBall_subset_closedBall (houter i).le).trans (C.closedBall_subset_source i)
  obtain ⟨K, hK, hl⟩ := C.exists_lipschitzOn_collar i (houter i)
  obtain ⟨s, hs, hu⟩ := C'.exists_inverseBounds i (houter i) le_rfl
  let L := max C.coordinates.bound (diam D / s)
  have hL : 0 ≤ L := C.coordinates.bound_pos.le.trans (le_max_left _ _)
  refine ⟨t i, ⟨K, zero_le_one.trans hK⟩, ⟨L, hL⟩, ht i, houter i, hsrc,
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => hl y hy x hx), ?_, ?_⟩
  · intro x hx y hy
    change dist x y ≤ L * dist (e x) (e y)
    by_cases h : dist (e x) (e y) < s
    · have hxy : e x ∈ ball (e y) s := h
      have hh := (hu y hy).2.2 _ hxy _ (mem_ball_self hs)
      change dist (e.symm (e x)) (e.symm (e y)) ≤
        C.coordinates.bound * dist (e x) (e y) at hh
      rw [e.left_inv (hsrc hx), e.left_inv (hsrc hy)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · have hd : diam D ≤ L * s := (div_le_iff₀ hs).mp (le_max_right _ _)
      have hDc : IsCompact D := isCompact_closedBall _ _
      exact (dist_le_diam_of_mem hDc.isBounded hx hy).trans
        (hd.trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) hL))
  · intro x hx
    have hx' : x ∈ (chartAt H (C.centre i)).source := by
      rw [← extChartAt_source (I := I)]
      exact hsrc hx
    exact ⟨contMDiffOn_extChartAt.contMDiffAt
      ((chartAt H (C.centre i)).open_source.mem_nhds hx'),
      (isInvertible_mfderiv_extChartAt (hsrc hx)).injective⟩

end RenormalisationCLT.Pesin.CollaredTangentAtlas
