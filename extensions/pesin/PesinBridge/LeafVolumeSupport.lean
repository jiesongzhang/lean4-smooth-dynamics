import PesinBridge.SupportGerm
import RenormalisationCLT.Manifold.ChartMetric

/-!
# Local absolute continuity and tube support

A local inverse to the fast disk is Lipschitz near its center. Images
of open parameter patches there have positive Hausdorff measure, giving
full local support for the leaf volume. Domination of this volume on a
single tube suffices to transfer that support to a conditional measure.
-/

open Filter Topology MeasureTheory Set Bundle Manifold Metric
open scoped ContDiff Manifold NNReal ENNReal MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

section Transfer

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {f : X ≃ X}
    {x : X} {t : ℝ} {s : Set X} {ρ η : Measure X}

/-- Support transfers from a reference measure to any measure dominating
its restriction to a neighborhood in the tube topology. Neither the tubes
nor the restricting set need to be measurable. -/
theorem TubeSupport.of_restrict_ac (h : TubeSupport f t x ρ)
    (hinner : ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ s)
    (hac : ρ.restrict s ≪ η) : TubeSupport f t x η := by
  obtain ⟨r, hr, hsub⟩ := hinner
  intro R hR
  obtain ⟨u, hu, hpos⟩ := h (min r R) (lt_min hr hR)
  refine ⟨u, hu, fun y hy ε hε => hac.pos_mono ?_⟩
  refine (hpos y hy ε hε).trans_le ((measure_mono ?_).trans (Measure.le_restrict_apply _ _))
  rintro z ⟨hz, hzt⟩
  have hmono {v : ℝ} (hv : min r R ≤ v) : z ∈ Tube f t v x :=
    fun i => (hzt i).trans (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le)
  exact ⟨⟨hz, hmono (min_le_right _ _)⟩, hsub (hmono (min_le_left _ _))⟩

end Transfer

section Local

variable {d : ℕ} {M : Type*}
local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable [MetricSpace M] [ChartedSpace E(d) M] [IsManifold I(d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I(d) x)]
    [IsContinuousRiemannianBundle E(d) (fun x : M => TangentSpace I(d) x)]
    [IsRiemannianManifold I(d) M]

/-- The selected chart is Lipschitz between any two points in a sufficiently
small neighborhood of its center. -/
private theorem chart_lipschitz_nhds (x : M) :
    ∃ (K : ℝ≥0) (S : Set M), S ∈ 𝓝 x ∧ LipschitzOnWith K (extChartAt I(d) x) S := by
  obtain ⟨C, hC, hbound⟩ := eventually_norm_trivializationAt_lt E(d) (TangentSpace I(d)) x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (chart_source_mem_nhds E(d) x) hbound)
  refine ⟨⟨C, hC.le⟩, ball x (r / 4), ball_mem_nhds x (by positivity), ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have hsub' : ball z (r / 2) ⊆ ball x r := by
    intro w hw
    rw [mem_ball] at hz hw ⊢
    linarith [dist_triangle w z x]
  have hdist : dist y z < r / 2 := by
    rw [mem_ball] at hy hz
    linarith [dist_triangle y x z, dist_comm x z]
  have hchart : ball z (r / 2) ⊆ (chartAt E(d) x).source :=
    fun _ hw => (hsub (hsub' hw)).1
  apply RenormalisationCLT.Manifold.dist_coord_le_of_norm_mfderiv_ball hC hdist
    (contMDiffOn_extChartAt.mono hchart)
  intro w hw
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt (hchart hw)]
  exact (hsub (hsub' hw)).2.le

private theorem coord_lipschitz_nhds {k : ℕ} {x : M} {g : M → E(k)}
    (hg : ContMDiffAt I(d) I(k) 1 g x) :
    ∃ (K : ℝ≥0) (S : Set M), S ∈ 𝓝 x ∧ LipschitzOnWith K g S := by
  let e := extChartAt I(d) x
  have hrep : ContDiffAt ℝ 1 (g ∘ e.symm) (e x) := by
    simpa [e, writtenInExtChartAt, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hg).2
  obtain ⟨K, U, hU, hK⟩ := hrep.exists_lipschitzOnWith
  obtain ⟨J, V, hV, hJ⟩ := chart_lipschitz_nhds (d := d) x
  have he : ContinuousAt e x := continuousAt_extChartAt x
  let S := V ∩ e ⁻¹' U ∩ e.source
  have hs : S ∈ 𝓝 x := inter_mem (inter_mem hV (he hU)) (extChartAt_source_mem_nhds x)
  have hl : LipschitzOnWith (K * J) ((g ∘ e.symm) ∘ e) S :=
    hK.comp (hJ.mono (fun _ hy => hy.1.1)) (fun _ hy => hy.1.2)
  refine ⟨K * J, S, hs, ?_⟩
  intro y hy z hz
  simpa only [Function.comp_apply, e.left_inv hy.2, e.left_inv hz.2] using hl hy hz

end Local

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

variable {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(d) M]
    [MeasurableSpace M] [BorelSpace M] {β : ℝ} {L : ImmersedLeaf I(d) M β}
    {f : M ≃ M} {x : M} {t : ℝ} {s : Set M} {η : Measure M}

/-- The pushforward of any parameter measure positive on open sets gives
positive mass to every nonempty open parameter patch. -/
theorem diskSupport_map_param (L : ImmersedLeaf I(d) M β)
    (ν : Measure E(L.dim)) [ν.IsOpenPosMeasure] : DiskSupport L (ν.map L.param) := by
  refine Eventually.of_forall fun v U hU hv => ?_
  exact (hU.measure_pos ν ⟨v, hv⟩).trans_le
    (Measure.le_map_apply_image L.holder.1.continuous.measurable.aemeasurable U)

variable [IsManifold I(d) ∞ M] [RiemannianBundle (fun x : M => TangentSpace I(d) x)]

/-- Domination of parameter Lebesgue measure on an inner tube suffices
for tube support without any Riemannian metric comparison. -/
theorem FastDisk.tubeSupport_of_param (hL : FastDisk I(d) f t x L)
    (hinner : ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ s)
    (hac : (volume.map L.param).restrict s ≪ η) : TubeSupport f t x η :=
  (hL.tubeSupport_iff_diskSupport.mpr (diskSupport_map_param L volume)).of_restrict_ac
    hinner hac

variable [IsContinuousRiemannianBundle E(d) (fun x : M => TangentSpace I(d) x)]
    [IsRiemannianManifold I(d) M]

/-- Every open parameter patch meeting a sufficiently small neighborhood
of the center has positive leaf volume. The inverse coordinate bounds its
Hausdorff measure below by that of a nonempty open subset of parameter space. -/
theorem FastDisk.diskSupport_volume (hL : FastDisk I(d) f t x L) : DiskSupport L L.volume := by
  obtain ⟨e, hctrl, he⟩ := hL.control
  have hc : L.param 0 = x := hL.center
  subst x
  obtain ⟨K, V, hV, hK⟩ := coord_lipschitz_nhds (he.of_le (by simp))
  obtain ⟨D, _, hD, _, hinv⟩ := hctrl.inverse
  obtain ⟨R, hR, hRD⟩ := exists_between hD
  obtain ⟨U, hsub, hU, h₀⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (tube_preimage_mem_of_leafControl hctrl hR)
      (L.holder.1.continuous.continuousAt hV))
  have hleft (v : E(L.dim)) (hv : v ∈ U) : e (L.param v) = v := by
    apply L.injective
    have ht : L.param v ∈ Tube f t R (L.param 0) := (hsub hv).1
    exact (hinv _ fun i => (ht i).trans_lt (mul_lt_mul_of_pos_right hRD (Real.exp_pos _))).1
  unfold DiskSupport
  filter_upwards [hU.mem_nhds h₀] with v hv W hW hw
  have hpos : 0 < (μH[(L.dim : ℝ)] : Measure E(L.dim)) (U ∩ W) := by
    simpa only [finrank_euclideanSpace_fin] using
      (hU.inter hW).measure_pos (μH[Module.finrank ℝ E(L.dim)]) ⟨v, hv, hw⟩
  have hinc : U ∩ W ⊆ e '' (L.param '' (U ∩ W)) :=
    fun z hz => ⟨L.param z, mem_image_of_mem L.param hz, hleft z hz.1⟩
  have hpatch : L.param '' (U ∩ W) ⊆ V :=
    image_subset_iff.mpr fun _ hz => (hsub hz.1).2
  have hbound := (hK.mono hpatch).hausdorffMeasure_image_le (Nat.cast_nonneg L.dim)
  have hmass := (ENNReal.mul_pos_iff.mp
    (hpos.trans_le ((measure_mono hinc).trans hbound))).2
  unfold ImmersedLeaf.volume
  rw [Measure.restrict_eq_self _ (image_subset_range _ _)]
  exact hmass.trans_le (measure_mono (image_mono inter_subset_right))

/-- Local domination of the intrinsic leaf volume implies tube support. -/
theorem FastDisk.tubeSupport_of_volume (hL : FastDisk I(d) f t x L)
    (hinner : ∃ r : ℝ, 0 < r ∧ Tube f t r x ⊆ s)
    (hac : L.volume.restrict s ≪ η) : TubeSupport f t x η :=
  (hL.tubeSupport_iff_diskSupport.mpr hL.diskSupport_volume).of_restrict_ac hinner hac

end InvariantGraphs
