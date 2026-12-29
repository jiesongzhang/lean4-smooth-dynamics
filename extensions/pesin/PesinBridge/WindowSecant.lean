import PesinBridge.WindowCharts
import PesinBridge.WindowLinear

/-!
# A vertical tangent estimate controls nearby pairs

A secant with small projection is subject to the vertical derivative
bound. A secant with a large projection costs a multiple of its projected
length. This latter multiple and the neighborhood can depend arbitrarily
on the iterate and the center.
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
    [CompactSpace N] [IsRiemannianManifold I(d) N]
    [MetricSpace M] [ChartedSpace E(k) M] [IsManifold I(k) ∞ M]
    [RiemannianBundle R(k,M)] [MeasurableSpace M] {μ : Measure M}
    [CompactSpace M] [IsRiemannianManifold I(k) M]

set_option maxHeartbeats 1400000 in
/-- Only the first alternative needs a constant uniform in the map. -/
theorem vertical_secant (A : CollaredTangentAtlas I(d) ν)
    (B : CollaredTangentAtlas I(k) μ) {g : N → N} {p : N → M} {x : N} {r : ℝ}
    (hg : MDifferentiableAt I(d) I(d) g x) (hp : MDifferentiableAt I(d) I(k) p x)
    (hr : 0 < r)
    (hk : ∀ v, mfderiv I(d) I(k) p x v = 0 → ‖mfderiv I(d) I(d) g x v‖ ≤ r * ‖v‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      dist (g y) (g x) ≤ 2 * A.coordinates.bound ^ 4 * r * dist y x ∨
      dist (g y) (g x) ≤ C * dist (p y) (p x) := by
  let L := A.coordinates.bound
  have hL : 0 < L := A.coordinates.bound_pos
  have hB := B.coordinates.bound_pos
  have hl : 0 < L * (r * L) := by positivity
  have hh := windowLinear (selected_derivative A A x hg) (selected_derivative A B x hp) hl
  have haux : ∀ v, ((B.coordinates.equiv (p x)).toContinuousLinearMap.comp
      ((mfderiv I(d) I(k) p x).comp (A.coordinates.equiv x).symm.toContinuousLinearMap)) v = 0 →
      ‖((A.coordinates.equiv (g x)).toContinuousLinearMap.comp
      ((mfderiv I(d) I(d) g x).comp (A.coordinates.equiv x).symm.toContinuousLinearMap)) v‖ ≤
        L * (r * L) * ‖v‖ := by
    intro v hv
    simp only [ContinuousLinearMap.comp_apply] at hv ⊢
    have hz := (B.coordinates.equiv (p x)).map_eq_zero_iff.mp hv
    refine ((A.coordinates.equiv (g x)).toContinuousLinearMap.le_opNorm _).trans ?_
    rw [mul_assoc L, mul_assoc r]
    refine mul_le_mul (A.coordinates.norm_equiv_le _) ((hk _ hz).trans ?_) (norm_nonneg _) hL.le
    exact mul_le_mul_of_nonneg_left
      (((A.coordinates.equiv x).symm.toContinuousLinearMap.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (A.coordinates.norm_symm_le _) (norm_nonneg _))) hr.le
  obtain ⟨C, hC, hdist⟩ := hh haux
  let e := selected A x
  have hx : x ∈ e.source := A.mem_chart_source x
  have hs : e.source ∈ 𝓝 x :=
    (isOpen_extChartAt_source (I := I(d)) (A.centre (A.pick x))).mem_nhds hx
  have hc : ContinuousAt e x :=
    (continuousOn_extChartAt (I := I(d)) (A.centre (A.pick x))).continuousAt hs
  refine ⟨L * (C * B.coordinates.bound), by positivity, ?_⟩
  filter_upwards [hs, selected_metric A x, hg.continuousAt.eventually (selected_metric A (g x)),
    hp.continuousAt.eventually (selected_metric B (p x)), hc.eventually hdist]
    with y hy hd hg' hp' h
  simp only [Function.comp_apply, show (selected A x).symm (e y) = y from e.left_inv hy,
    show (selected A x).symm (selected A x x) = x from e.left_inv hx] at h
  rcases h with h | h
  · left
    refine hg'.2.trans ((mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left hd.1 (by positivity))) hL.le).trans_eq ?_)
    unfold L
    ring
  · right
    refine hg'.2.trans ((mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left hp'.1 hC.le)) hL.le).trans_eq ?_)
    unfold L
    ring

end InvariantGraphs
