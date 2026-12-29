import PesinBridge.Global
import PesinBridge.OrbitTopology

/-!
# Intrinsic tube topology of global fast leaves

The spectral cut produces a single parameterization on almost every
leaf for which closed backward tubes are a neighborhood basis at all
parameters. No exceptional set is removed inside those leaves.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts

namespace InvariantGraphs

private theorem choose_tube_error {σ τ a β : ℝ} (ht : 0 < τ) (hs : σ < τ) (ha : τ < a) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * (ε / (β / 2)) ≤ τ ∧
      σ + ε < τ - ε / (β / 2) ∧ τ + ε / (β / 2) < a - ε := by
  have hc : ContinuousAt (fun e : ℝ => e / (β / 2)) 0 := continuousAt_id.div_const _
  have h₁ : ∀ᶠ e : ℝ in 𝓝 0, 2 * (e / (β / 2)) < τ :=
    (hc.const_mul 2).eventually_lt_const (by simpa using ht)
  have h₂ : ∀ᶠ e : ℝ in 𝓝 0, σ + e < τ - e / (β / 2) :=
    (continuousAt_const.add continuousAt_id).eventually_lt (continuousAt_const.sub hc)
      (by simpa using hs)
  have h₃ : ∀ᶠ e : ℝ in 𝓝 0, τ + e / (β / 2) < a - e :=
    (continuousAt_const.add hc).eventually_lt (continuousAt_const.sub continuousAt_id)
      (by simpa using ha)
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨ε, he, hε, hl, hu⟩ :=
    (hpos.and
      ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε, he, hε.le, hl, hu⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

local notation "Eu(" d ")" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1800000 in
/-- The fast disk at an intrinsic spectral gap carries the tube topology
at each parameter, including points away from its center. -/
theorem fastLeaf_gap_control_topology {β σ τ a : ℝ} (F : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic F μ)
    (ht : 0 < τ) (hs : σ < τ) (ha : τ < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I F x ∩ Ioi σ) a) :
    ∃ du : ℕ, 0 < du ∧ ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.dim = du ∧
      FastDisk I F.toHomeomorph.toEquiv τ x L ∧ TubeTopology F.toHomeomorph.toEquiv τ L.param := by
  obtain ⟨ε, heps, hτ, hlo, hhi⟩ := choose_tube_error (β := β) ht hs ha
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g, hg.continuous, hmetric⟩
  obtain ⟨C⟩ := exists_collaredTangentAtlas I μ
  let J : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨du, ds, hu, _, hD⟩ :=
    exists_gap_frames F.toDiffeomorph μ he (hs.trans ha) hgap C.coordinates J
  obtain ⟨D⟩ := hD ε heps
  refine ⟨du, hu, ?_⟩
  have hreg : ∀ᵐ x ∂μ, x ∈ D.data.reg := ae_iff.mpr D.data.measure_reg_compl
  filter_upwards [hreg] with z hz
  let w : D.data.reg := ⟨z, hz⟩
  obtain ⟨x, Φ, hΦ, ⟨steps⟩, hAffine, hzero⟩ :=
    D.exists_steps_center F.holder F.β_pos F.β_le_one w
  obtain ⟨P, hp, hr, hinj, hC, hi, hctrl, htop, htan⟩ := steps.fast_manifold_control_topology (F := F)
    (fun i => D.step_expand (x i)) (fun i => D.step_slow (x i)) heps.le hτ hlo hhi hAffine
  change Φ 0 0 = z at hΦ
  have hbase := hp.trans hΦ
  refine ⟨⟨du, P, hC, hinj, hi⟩, rfl, ⟨hbase, ?_, ?_, ?_⟩, htop⟩
  · rw [fastLeaf_eq, ← hΦ, ← hr]
  · refine ⟨fun y => ((Φ 0).symm y).1, hctrl, ?_⟩
    rw [hzero]
    have hz' : z ∈ (D.chart w).target := by
      have hh : (0 : Eu(du) × Eu(ds)) ∈ (D.chart w).source := by
        rw [GapLinearData.chart, mem_affineChart_source, map_zero, zero_add]
        exact (extChartAt I _).map_source (C.mem_chart_source w)
      have hh' := (D.chart w).map_source hh
      rw [D.chart_zero] at hh'
      exact hh'
    have hfst : ContMDiff 𝓘(ℝ, Eu(du) × Eu(ds)) 𝓘(ℝ, Eu(du)) ∞ Prod.fst :=
      contMDiff_iff_contDiff.mpr contDiff_fst
    exact (hfst _).comp z (contMDiffAt_symm_affineChart hz')
  · intro v
    have hε : ε ≤ ε / (β / 2) := le_div_self heps.le
      (by linarith [F.β_pos]) (by linarith [F.β_le_one])
    have ht' := D.frame_fast_iff_tangent (τ := τ) (by linarith) (by linarith) w v
    refine Iff.trans ?_ ht'
    have hh := D.center_tangent w (P := P) hbase
      (htan _ _ (D.coord w) hzero (C.mem_chart_source w))
    have hframe (u : Eu(du)) :
        C.coordinates.euclideanCoordinates J z (mfderiv 𝓘(ℝ, Eu(du)) I P 0 u) =
          D.data.frame w (u, 0) := by
      refine Eq.trans ?_ (hh u)
      exact congrArg (fun y => C.coordinates.euclideanCoordinates J y
        (mfderiv 𝓘(ℝ, Eu(du)) I P 0 u)) hbase.symm
    change (∃ u, mfderiv 𝓘(ℝ, Eu(du)) I P 0 u = v) ↔ _
    refine exists_congr fun u => ?_
    rw [← hframe u]
    exact (C.coordinates.euclideanCoordinates J z).injective.eq_iff.symm

end InvariantGraphs
