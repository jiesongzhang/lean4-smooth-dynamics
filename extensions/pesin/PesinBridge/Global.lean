import PesinBridge.Paper
import PesinBridge.Atlas
import PesinBridge.Intrinsic

/-!
# An intermediate fast manifold from the intrinsic Lyapunov spectrum

The hypotheses refer only to the diffeomorphism and its ergodic measure.
They allow positive exponents below the chosen cutoff.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts

namespace InvariantGraphs

private theorem choose_error {σ τ a β : ℝ} (ht : 0 < τ) (hs : σ < τ) (ha : τ < a) :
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

/-- An immersed fast leaf, with a smooth local coordinate and an intrinsic
backward decay test for its tangent space. The coordinate is only used on
the distinguished local branch. -/
structure FastDisk {β : ℝ} (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (F : M ≃ M) (τ : ℝ) (x : M) (L : ImmersedLeaf I M β) : Prop where
  center : L.center = x
  leaf : FastLeaf F τ x = range L.param
  control : ∃ e : M → Eu(L.dim), LeafControl F τ L.param e ∧
    ContMDiffAt I 𝓘(ℝ, Eu(L.dim)) ∞ e x
  tangent : ∀ v : TangentSpace I x,
    v ∈ range (mfderiv 𝓘(ℝ, Eu(L.dim)) I L.param 0) ↔
      ∃ r : ℝ, τ < r ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
        ‖mfderiv I I (F.symm^[n]) x v‖ ≤ B * Real.exp (-r * n)

set_option maxHeartbeats 1800000 in
/-- If a is the first Lyapunov exponent above σ, every fixed positive τ
strictly between σ and a defines a fast set which, almost everywhere, is
an injectively immersed C¹⁺β leaf of constant positive dimension. -/
theorem fastLeaf_gap_control {β σ τ a : ℝ} (F : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic F μ)
    (ht : 0 < τ) (hs : σ < τ) (ha : τ < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I F x ∩ Ioi σ) a) :
    ∃ du : ℕ, 0 < du ∧ ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.dim = du ∧
      FastDisk I F.toHomeomorph.toEquiv τ x L := by
  obtain ⟨ε, heps, hτ, hlo, hhi⟩ := choose_error (β := β) ht hs ha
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
  obtain ⟨P, hp, hr, hinj, hC, hi, hctrl, htan⟩ := steps.fast_manifold_control (F := F)
    (fun i => D.step_expand (x i)) (fun i => D.step_slow (x i)) heps.le hτ hlo hhi hAffine
  change Φ 0 0 = z at hΦ
  have hbase := hp.trans hΦ
  refine ⟨⟨du, P, hC, hinj, hi⟩, rfl, hbase, ?_, ?_, ?_⟩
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

theorem fastLeaf_gap {β σ τ a : ℝ} (F : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic F μ)
    (ht : 0 < τ) (hs : σ < τ) (ha : τ < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I F x ∩ Ioi σ) a) :
    ∃ du : ℕ, 0 < du ∧ ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.center = x ∧
      L.dim = du ∧ FastLeaf F.toHomeomorph.toEquiv τ x = range L.param := by
  obtain ⟨du, hu, h⟩ := fastLeaf_gap_control F μ he ht hs ha hgap
  refine ⟨du, hu, ?_⟩
  filter_upwards [h] with z hz
  obtain ⟨L, hd, hL⟩ := hz
  exact ⟨L, hL.center, hd, hL.leaf⟩

private theorem cut_in_finite_spectrum {S : Set ℝ} {τ : ℝ}
    (hS : S.Finite) (ht : 0 < τ) (hfree : τ ∉ S) (hne : (S ∩ Ioi τ).Nonempty) :
    ∃ σ a, σ < τ ∧ τ < a ∧ IsLeast (S ∩ Ioi σ) a := by
  obtain ⟨σ, hσ, hmax⟩ := ((hS.inter_of_left (Iio τ)).insert 0).exists_maximal
    ⟨0, mem_insert _ _⟩
  have hs : σ < τ := by
    rcases mem_insert_iff.mp hσ with rfl | h
    · exact ht
    · exact h.2
  obtain ⟨a, ha, hmin⟩ := (hS.inter_of_left (Ioi τ)).exists_minimal hne
  refine ⟨σ, a, hs, ha.2, ⟨ha.1, hs.trans ha.2⟩, ?_⟩
  rintro c ⟨hc, hsc⟩
  have htc : τ < c := by
    rcases lt_trichotomy τ c with h | rfl | h
    · exact h
    · exact (hfree hc).elim
    · exact (not_le_of_gt hsc (hmax (mem_insert_of_mem _ ⟨hc, h⟩) (le_of_lt hsc))).elim
  exact le_of_not_gt fun h => h.not_ge (hmin ⟨hc, htc⟩ h.le)

/-- A positive threshold outside the spectrum, with at least one exponent
above it, suffices. Ergodicity supplies the two common endpoints of the gap. -/
theorem fastLeaf_off_spectrum {β τ : ℝ} (F : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic F μ) (ht : 0 < τ)
    (hcut : ∀ᵐ x ∂μ, τ ∉ exponentsAt I F x ∧ (exponentsAt I F x ∩ Ioi τ).Nonempty) :
    ∃ du : ℕ, 0 < du ∧ ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.center = x ∧
      L.dim = du ∧ FastLeaf F.toHomeomorph.toEquiv τ x = range L.param := by
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g, hg.continuous, hmetric⟩
  obtain ⟨k, rates, _, hr⟩ := exists_ae_lyapunov_spectrum F.toDiffeomorph μ he
  change ∀ᵐ x ∂μ, exponentsAt I F x = range rates at hr
  obtain ⟨x, hx, hc⟩ := (hr.and hcut).exists
  rw [hx] at hc
  obtain ⟨σ, a, hs, ha, hleast⟩ := cut_in_finite_spectrum (finite_range rates) ht hc.1 hc.2
  apply fastLeaf_gap F μ he ht hs ha
  filter_upwards [hr] with y hy
  rwa [hy]

end InvariantGraphs
