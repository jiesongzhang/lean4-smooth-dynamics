import PesinBridge.WindowCut

/-!
# Uniform chart constants for vertical derivatives

The atlas is fixed before choosing the iterate. Its comparison constants
are independent of both the initial and final points.
-/

open MeasureTheory Bundle Manifold Set Filter Metric RenormalisationCLT.Pesin
open scoped Topology Manifold ContDiff

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [IsManifold I(d) ∞ N]
    [RiemannianBundle R(d,N)] [MeasurableSpace N] {ν : Measure N}
    [MetricSpace M] [ChartedSpace E(k) M] [IsManifold I(k) ∞ M]
    [RiemannianBundle R(k,M)] [MeasurableSpace M] {μ : Measure M}

noncomputable def selected (A : CollaredTangentAtlas I(d) ν) (x : N) :=
  extChartAt I(d) (A.centre (A.pick x))

theorem selected_metric [CompactSpace N] [IsRiemannianManifold I(d) N]
    (A : CollaredTangentAtlas I(d) ν) (x : N) :
    ∀ᶠ y in 𝓝 x, dist (selected A x y) (selected A x x) ≤ A.coordinates.bound * dist y x ∧
      dist y x ≤ A.coordinates.bound * dist (selected A x y) (selected A x x) := by
  let i := A.pick x
  let e := selected A x
  have h := A.inner_lt_outer i
  have hx : x ∈ e.source := A.mem_chart_source x
  have hs : e.source ∈ 𝓝 x := (isOpen_extChartAt_source (I := I(d)) (A.centre i)).mem_nhds hx
  have hc : ContinuousAt e x := (continuousOn_extChartAt (I := I(d)) (A.centre i)).continuousAt hs
  obtain ⟨r, hr, ha⟩ := A.exists_inverseBounds i h le_rfl
  have hB := (ha x (ball_subset_closedBall (A.pick_mem x))).2.2
  filter_upwards [ball_mem_nhds x (sub_pos.mpr h), hc (ball_mem_nhds (e x) hr),
    hs] with y hy hy' hy''
  refine ⟨A.dist_extChartAt_le i (ball_subset_closedBall (A.pick_mem x)) hy, ?_⟩
  have hl := hB (e y) hy' (e x) (mem_ball_self hr)
  change dist (e.symm (e y)) (e.symm (e x)) ≤ _ at hl
  rwa [e.left_inv hy'', e.left_inv hx] at hl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Derivative of a map between two possibly different atlas charts. -/
theorem selected_derivative (A : CollaredTangentAtlas I(d) ν)
    (B : CollaredTangentAtlas I(k) μ) {g : N → M} (x : N)
    (hg : MDifferentiableAt I(d) I(k) g x) :
    HasFDerivAt (selected B (g x) ∘ g ∘ (selected A x).symm)
      ((B.coordinates.equiv (g x)).toContinuousLinearMap.comp
        ((mfderiv I(d) I(k) g x).comp (A.coordinates.equiv x).symm.toContinuousLinearMap))
      (selected A x x) := by
  let e := selected A x
  let l := selected B (g x)
  have hx : x ∈ e.source := A.mem_chart_source x
  have hy : g x ∈ l.source := B.mem_chart_source _
  have hxt : x ∈ (chartAt E(d) (A.centre (A.pick x))).source := by
    simpa only [e, selected, extChartAt_source] using hx
  have hyt : g x ∈ (chartAt E(k) (B.centre (B.pick (g x)))).source := by
    simpa only [l, selected, extChartAt_source] using hy
  have hd : MDifferentiableAt I(k) I(k) l (g x) := mdifferentiableAt_extChartAt hyt
  have hi : MDifferentiableAt I(d) I(d) e.symm (e x) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I(d))
      (x := A.centre (A.pick x)) ((extChartAt I(d) _).map_source hx)
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hc : MDifferentiableAt I(d) I(k) (l ∘ g) (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact hd.comp x hg
  have hdiff := mdifferentiableAt_iff_differentiableAt.mp (hc.comp _ hi)
  have he : (A.coordinates.equiv x).symm.toContinuousLinearMap =
      mfderiv I(d) I(d) e.symm (e x) := by
    have htr : x ∈ (trivializationAt E(d) (TangentSpace I(d)) (A.centre (A.pick x))).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet (I := I(d))]
    change _ = mfderiv I(d) I(d) (extChartAt I(d) (A.centre (A.pick x))).symm
      (extChartAt I(d) (A.centre (A.pick x)) x)
    rw [← mfderivWithin_univ, ← I(d).range_eq_univ, ← TangentBundle.symmL_trivializationAt hxt]
    ext v
    apply (A.coordinates.equiv x).injective
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    change _ = (A.coordinates.equiv x).toContinuousLinearMap _
    rw [A.coordinates_eq, Trivialization.continuousLinearMapAt_symmL _ htr]
  have hl : (B.coordinates.equiv (g x)).toContinuousLinearMap = mfderiv I(k) I(k) l (g x) := by
    rw [B.coordinates_eq, TangentBundle.continuousLinearMapAt_trivializationAt hyt]
    rfl
  have hh := mfderiv_comp (e x) hc hi
  rw [mfderiv_eq_fderiv, e.left_inv hx, mfderiv_comp x hd hg, ← he, ← hl] at hh
  have hh' : fderiv ℝ ((l ∘ g) ∘ e.symm) (e x) =
      (B.coordinates.equiv (g x)).toContinuousLinearMap.comp
        ((mfderiv I(d) I(k) g x).comp (A.coordinates.equiv x).symm.toContinuousLinearMap) := hh
  rw [← hh']
  exact hdiff.hasFDerivAt

end InvariantGraphs
