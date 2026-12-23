import PesinBridge.Atlas

/-!
# Two-point metric estimates in the adapted orbit charts

The coordinate operator has a uniform upper bound, so passing from
adapted coordinates to the manifold does not cost a tempering factor.
The reverse estimate uses a single frame comparison constant.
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

local notation "W" => EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)

set_option maxHeartbeats 1000000 in
/-- One radius and one two-point comparison constant work along every
regular orbit. The forward estimate is uniform over the regular set. -/
theorem exists_chart_pairs [Nonempty M] :
    ∃ s > (0 : ℝ), ∃ L > (0 : ℝ), ∀ x : D.data.reg,
      ∀ p ∈ closedBall (0 : W) s, ∀ q ∈ closedBall (0 : W) s,
        dist (D.chart x p) (D.chart x q) ≤ L * ‖p - q‖ ∧
        ‖p - q‖ ≤ L * D.data.K x * dist (D.chart x p) (D.chart x q) := by
  classical
  have : Nonempty (Fin C.N) := ⟨C.pick (Classical.arbitrary M)⟩
  choose t ht houter using fun i => exists_between (C.inner_lt_outer i)
  choose r hr hlocal using fun i => C.exists_inverseBounds i (ht i) (houter i).le
  choose k _ hk using fun i => C.exists_lipschitzOn_collar i (houter i)
  let R := Finset.univ.inf' Finset.univ_nonempty r
  have hR : 0 < R := (Finset.lt_inf'_iff _).mpr fun i _ => hr i
  let Z := 2 * ‖J.symm.toContinuousLinearMap‖
  let B := ‖J.toContinuousLinearMap‖
  let L := max 1 (max (C.coordinates.bound * Z)
    (B * Finset.univ.sup' Finset.univ_nonempty k))
  have hZ : 0 ≤ Z := by unfold Z; positivity
  let s := R / (Z + 1)
  have hs : 0 < s := div_pos hR (by positivity)
  have hsR : Z * s < R := by
    have he : s * (Z + 1) = R := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨s, hs, L, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x p hp q hq
  let i := C.pick x
  let e := extChartAt I (C.centre i)
  let y (v : W) := D.coord x v + e x
  have hy (v : W) (hv : v ∈ closedBall 0 s) : y v ∈ ball (e x) (r i) := by
    rw [mem_ball, dist_eq_norm]
    unfold y
    rw [add_sub_cancel_right]
    refine ((D.coord x).toContinuousLinearMap.le_opNorm v).trans_lt ?_
    exact (mul_le_mul (D.coord_bounds x).1 (mem_closedBall_zero_iff.mp hv)
      (norm_nonneg _) hZ).trans_lt (hsR.trans_le (Finset.inf'_le r (Finset.mem_univ i)))
  obtain ⟨htr, hcollar, hinv⟩ := hlocal i x (ball_subset_closedBall (C.pick_mem x))
  have hdiff : dist (y p) (y q) = ‖D.coord x (p - q)‖ := by
    unfold y
    rw [dist_add_right, dist_eq_norm, map_sub]
  change dist (e.symm (y p)) (e.symm (y q)) ≤ _ ∧
    ‖p - q‖ ≤ L * D.data.K x * dist (e.symm (y p)) (e.symm (y q))
  constructor
  · refine (hinv _ (hy p hp) _ (hy q hq)).trans ?_
    rw [hdiff]
    have hop : ‖D.coord x (p - q)‖ ≤ Z * ‖p - q‖ :=
      ((D.coord x).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (D.coord_bounds x).1 (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hop C.coordinates.bound_pos.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (norm_nonneg _)
  · have hu := hk i _ (ball_subset_closedBall (hcollar (hy q hq))) _
      (ball_subset_closedBall (hcollar (hy p hp)))
    change dist (e (e.symm (y p))) (e (e.symm (y q))) ≤
      k i * dist (e.symm (y p)) (e.symm (y q)) at hu
    rw [e.right_inv (htr (hy p hp)), e.right_inv (htr (hy q hq)), hdiff] at hu
    have hK := zero_le_one.trans (D.data.one_le_K x)
    have hB : 0 ≤ B := norm_nonneg _
    have hL : B * k i ≤ L := (mul_le_mul_of_nonneg_left
      (Finset.le_sup' k (Finset.mem_univ i)) hB).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    calc
      ‖p - q‖ = ‖(D.coord x).symm (D.coord x (p - q))‖ := by
        rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ (D.data.K x * B) * (k i * dist (e.symm (y p)) (e.symm (y q))) :=
        ((D.coord x).symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul (D.coord_bounds x).2 hu (norm_nonneg _) (mul_nonneg hK hB))
      _ = (B * k i) * D.data.K x * dist (e.symm (y p)) (e.symm (y q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hK) dist_nonneg

end SmoothDynamics.Pesin.GapLinearData
