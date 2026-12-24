import PesinBridge.TubeLocal
import PesinBridge.BiLipschitz
import RenormalisationCLT.Pesin.Unstable.LeafMetricBlocks
import RenormalisationCLT.Manifold.ChartMetric

/-!
# Distance comparison along a projected fast disk

An immersed parametrization is locally bi-Lipschitz for the ambient
Riemannian distance, even when the whole leaf is not embedded. Tube
control confines both points to the same parameter neighborhood.
-/

open Filter Topology Set Metric Bundle Manifold
open scoped ContDiff Manifold NNReal ENNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

private theorem lower_of_injective_deriv {d k : ℕ} {g : E(d) → E(k)} {u : E(d)}
    (hg : ContDiffAt ℝ 1 g u) (hi : Function.Injective (fderiv ℝ g u)) :
    ∃ (B : ℝ≥0) (s : Set E(d)), s ∈ 𝓝 u ∧ AntilipschitzWith B (s.domRestrict g) := by
  obtain ⟨B, hB, hanti⟩ := (fderiv ℝ g u).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hi)
  have ha : AntilipschitzWith B (fderiv ℝ g u) := hanti
  obtain ⟨c, hc, hcb⟩ := exists_between (inv_pos.mpr hB)
  obtain ⟨s, hs, happrox⟩ := (hg.hasStrictFDerivAt_fderiv one_ne_zero).approximates_deriv_on_nhds
    (Or.inr hc)
  refine ⟨(B⁻¹ - c)⁻¹, s, hs, ?_⟩
  convert! (ha.domRestrict s).add_lipschitzWith happrox.lipschitzWith_sub hcb
  simp [domRestrict]

section Immersion

variable {d : ℕ} {N : Type} [MetricSpace N] [ChartedSpace E(d) N]
  [IsManifold I(d) ∞ N] [RiemannianBundle R(d,N)]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  {β : ℝ}

private theorem local_chart_upper (x : N) :
    ∃ (K : ℝ≥0) (s : Set N), s ∈ 𝓝 x ∧ LipschitzOnWith K (extChartAt I(d) x) s := by
  obtain ⟨m, hm, he⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨m, hm.continuous, he⟩
  obtain ⟨C, hC, hbound⟩ := eventually_norm_trivializationAt_lt E(d) (TangentSpace I(d)) x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (chart_source_mem_nhds E(d) x) hbound)
  refine ⟨⟨C, hC.le⟩, ball x (r / 4), ball_mem_nhds x (by positivity), ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have hsmall : ball z (r / 2) ⊆ ball x r := by
    intro w hw
    exact mem_ball.mpr ((dist_triangle w z x).trans_lt (by linarith [mem_ball.mp hw, mem_ball.mp hz]))
  have hd : dist y z < r / 2 := (dist_triangle_right y z x).trans_lt
    (by linarith [mem_ball.mp hy, mem_ball.mp hz])
  have hchart : ball z (r / 2) ⊆ (chartAt E(d) x).source :=
    fun _ hw => (hsub (hsmall hw)).1
  apply RenormalisationCLT.Manifold.dist_coord_le_of_norm_mfderiv_ball hC hd
    (contMDiffOn_extChartAt.mono hchart)
  intro w hw
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt (hchart hw)]
  exact (hsub (hsmall hw)).2.le

/-- A local two-point inverse estimate for an immersed leaf. -/
theorem immersed_lower_on (P : ImmersedLeaf I(d) N β) (u : E(P.dim)) :
    ∃ (C : ℝ) (s : Set E(P.dim)), 0 < C ∧ s ∈ 𝓝 u ∧
      ∀ v ∈ s, ∀ w ∈ s, dist v w ≤ C * dist (P.param v) (P.param w) := by
  let e := extChartAt I(d) (P.param u)
  let g := e ∘ P.param
  have hg : ContDiffAt ℝ 1 g u :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_extChartAt.comp _ (P.holder.1 u))
  have hi : Function.Injective (mfderiv I(P.dim) I(d) g u) := by
    have hu : P.param u ∈ e.source := mem_of_mem_nhds (extChartAt_source_mem_nhds _)
    unfold g
    rw [mfderiv_comp _ (mdifferentiableAt_extChartAt (mem_chart_source _ _))
      ((P.holder.1 u).mdifferentiableAt one_ne_zero)]
    exact (isInvertible_mfderiv_extChartAt hu).injective.comp (P.immersion u)
  rw [mfderiv_eq_fderiv] at hi
  obtain ⟨B, S, hS, hB⟩ := lower_of_injective_deriv hg hi
  obtain ⟨J, V, hV, hJ⟩ := local_chart_upper (d := d) (P.param u)
  refine ⟨B * (J : ℝ) + 1, S ∩ P.param ⁻¹' V, by positivity,
    inter_mem hS (P.holder.1.continuous.continuousAt hV), ?_⟩
  intro v hv w hw
  have hb : dist v w ≤ B * dist (g v) (g w) := hB.le_mul_dist (⟨v,hv.1⟩ : S) ⟨w,hw.1⟩
  refine hb.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) dist_nonneg))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hJ.dist_le_mul _ hv.2 _ hw.2) B.coe_nonneg

/-- Local Lipschitz control of the inverse at any parameter. -/
theorem immersed_lower (P : ImmersedLeaf I(d) N β) (u : E(P.dim)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝 u, dist v u ≤ C * dist (P.param v) (P.param u) := by
  obtain ⟨C, s, hC, hs, h⟩ := immersed_lower_on P u
  exact ⟨C, hC, eventually_of_mem hs fun v hv => h v hv u (mem_of_mem_nhds hs)⟩

/-- On a bounded parameter ball the path length estimate is uniform. -/
theorem immersed_upper_ball (P : ImmersedLeaf I(d) N β) (r : ℝ) :
    ∃ A : ℝ≥0, LipschitzOnWith A P.param (closedBall 0 r) := by
  obtain ⟨m, hm, he⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨m, hm.continuous, he⟩
  obtain ⟨J, hJ⟩ := P.exists_norm_mfderiv_bound_on_closedBall r
  refine ⟨J.toNNReal, ?_⟩
  intro u hu v hv
  have h := (P.edist_param_le u v).trans
    (P.edist_le_of_convex (convex_closedBall _ _) hJ hu hv)
  rw [edist_dist u v, dist_comm u v, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul' (norm_nonneg _)]
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.le_coe_toNNReal _) (norm_nonneg _)))

/-- Local Lipschitz control of the parametrization at any parameter. -/
theorem immersed_upper (P : ImmersedLeaf I(d) N β) (u : E(P.dim)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝 u, dist (P.param v) (P.param u) ≤ C * dist v u := by
  obtain ⟨A, hA⟩ := immersed_upper_ball P (‖u‖ + 1)
  have hs : closedBall 0 (‖u‖ + 1) ∈ 𝓝 u :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith))) ball_subset_closedBall
  refine ⟨A + (1 : ℝ), by positivity, ?_⟩
  filter_upwards [hs] with v hv
  exact (hA.dist_le_mul v hv u (mem_of_mem_nhds hs)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

end Immersion

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {α β t : ℝ} {proj : N → M} {F : N ≃ N} {z : N}
  {P : ImmersedLeaf I(d) N β} {L : ImmersedLeaf I(k) M α}

/-- On one sufficiently small backward tube, the projection controls
ambient distances between every pair of points. -/
theorem DiskProjection.center_lower (h : DiskProjection proj P L) (hP : FastDisk I(d) F t z P) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ y ∈ Tube F t r z, ∀ w ∈ Tube F t r z,
      dist y w ≤ C * dist (proj y) (proj w) := by
  obtain ⟨A, hA⟩ := immersed_upper_ball P 1
  obtain ⟨B, V, hpos, hV, hB⟩ := immersed_lower_on L 0
  obtain ⟨g, hg, he⟩ := h.lift
  have hW : closedBall (0 : E(P.dim)) 1 ∩ {u | L.param (g u) = proj (P.param u)} ∈ 𝓝 0 :=
    inter_mem (closedBall_mem_nhds _ zero_lt_one) he
  obtain ⟨s, hs, _, _, hsub, hsub', _, _, hbij, K, _, hK⟩ := hg.bilipschitz hW hV
  obtain ⟨_, hctrl, _⟩ := hP.control
  obtain ⟨R, hR, hcover⟩ := tube_subset_image_of_leafControl hctrl hs
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  refine ⟨r, A * (K * B) + 1, hr, by positivity, ?_⟩
  have hc : P.param 0 = z := hP.center
  rw [← hc]
  intro y hy w hw
  obtain ⟨u, hu, rfl⟩ := hcover r hr hrR hy
  obtain ⟨v, hv, rfl⟩ := hcover r hr hrR hw
  have hdist : dist u v ≤ K * dist (g u) (g v) := hK.le_mul_dist (⟨u, hu⟩ : s) ⟨v, hv⟩
  have hlow := hB _ (hsub' (hbij.mapsTo hu)) _ (hsub' (hbij.mapsTo hv))
  rw [(hsub hu).2, (hsub hv).2] at hlow
  refine (hA.dist_le_mul _ (hsub hu).1 _ (hsub hv).1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hdist.trans (mul_le_mul_of_nonneg_left hlow K.coe_nonneg)) A.coe_nonneg

end InvariantGraphs
