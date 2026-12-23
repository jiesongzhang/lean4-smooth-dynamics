import PesinBridge.Global
import PesinBridge.Plateau

/-!
# One fast leaf throughout a spectral gap

For two fixed cutoffs the same adapted coordinates work if their error is
sufficiently small. Intersecting over rational pairs and using monotonicity
then puts every cutoff in the open gap on a single full-measure set.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

/-- Almost sure agreement at each ordered pair of rational arguments of an
antitone family implies simultaneous agreement throughout an open interval. -/
theorem ae_antitone_constant_Ioo {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [PartialOrder Y] {g : X → ℝ → Y} {b a : ℝ} (hg : ∀ x, Antitone (g x))
    (h : ∀ p q : ℚ, b < (p : ℝ) → (p : ℝ) ≤ q → (q : ℝ) < a →
      ∀ᵐ x ∂μ, g x p = g x q) :
    ∀ᵐ x ∂μ, ∀ s ∈ Ioo b a, ∀ t ∈ Ioo b a, g x s = g x t := by
  have hr : ∀ᵐ x ∂μ, ∀ p q : ℚ, b < (p : ℝ) → (p : ℝ) ≤ q → (q : ℝ) < a →
      g x p = g x q := by
    simpa only [ae_all_iff] using h
  filter_upwards [hr] with x hx s hs t ht
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (lt_min hs.1 ht.1)
  obtain ⟨q, hq', hq⟩ := exists_rat_btwn (max_lt hs.2 ht.2)
  obtain ⟨hps, hpt⟩ := lt_min_iff.mp hp'
  obtain ⟨hsq, htq⟩ := max_lt_iff.mp hq'
  have he := hx p q hp (hps.trans hsq).le hq
  exact ((hg x).eq_of_ge_of_le he hps.le hsq.le).trans
    ((hg x).eq_of_ge_of_le he hpt.le htq.le).symm

private theorem interval_error {σ τ υ a β : ℝ} (ht : 0 < τ) (hs : σ < τ) (ha : υ < a) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * (ε / (β / 2)) ≤ τ ∧
      σ + ε < τ - ε / (β / 2) ∧ υ + ε / (β / 2) < a - ε := by
  have hc : ContinuousAt (fun e : ℝ => e / (β / 2)) 0 := continuousAt_id.div_const _
  have h₁ : ∀ᶠ e : ℝ in 𝓝 0, 2 * (e / (β / 2)) < τ :=
    (hc.const_mul 2).eventually_lt_const (by simpa using ht)
  have h₂ : ∀ᶠ e : ℝ in 𝓝 0, σ + e < τ - e / (β / 2) :=
    (continuousAt_const.add continuousAt_id).eventually_lt (continuousAt_const.sub hc)
      (by simpa using hs)
  have h₃ : ∀ᶠ e : ℝ in 𝓝 0, υ + e / (β / 2) < a - e :=
    (continuousAt_const.add hc).eventually_lt (continuousAt_const.sub continuousAt_id)
      (by simpa using ha)
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨ε, he, hε, hl, hu⟩ :=
    (hpos.and ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε, he, hε.le, hl, hu⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

set_option maxHeartbeats 900000 in
/-- Fixed cutoffs in the same gap have almost surely equal fast sets. -/
theorem fastLeaf_gap_eq {β σ τ υ a : ℝ} (F : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic F μ)
    (ht : 0 < τ) (hs : σ < τ) (horder : τ ≤ υ) (ha : υ < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I F x ∩ Ioi σ) a) :
    ∀ᵐ x ∂μ, FastLeaf F.toHomeomorph.toEquiv τ x = FastLeaf F.toHomeomorph.toEquiv υ x := by
  obtain ⟨ε, heps, hτ, hlo, hhi⟩ := interval_error (β := β) ht hs ha
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g, hg.continuous, hmetric⟩
  obtain ⟨C⟩ := exists_collaredTangentAtlas I μ
  let J : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨_, _, _, _, hD⟩ := exists_gap_frames F.toDiffeomorph μ he
    ((hs.trans_le horder).trans ha) hgap C.coordinates J
  obtain ⟨D⟩ := hD ε heps
  have hreg : ∀ᵐ x ∂μ, x ∈ D.data.reg := ae_iff.mpr D.data.measure_reg_compl
  filter_upwards [hreg] with z hz
  obtain ⟨x, Φ, hΦ, ⟨steps⟩, haff⟩ := D.exists_steps F.holder F.β_pos F.β_le_one ⟨z, hz⟩
  change Φ 0 0 = z at hΦ
  rw [fastLeaf_eq, fastLeaf_eq, ← hΦ]
  exact steps.fast_leaf_eq (F := F) (fun i => D.step_expand (x i)) (fun i => D.step_slow (x i))
    heps.le hτ horder hlo hhi haff

/-- All positive cuts inside the gap define the same fast set on a single
full-measure set. The cut may now be chosen after the point. -/
theorem ae_fastLeaf_gap_constant {β σ a : ℝ} (F : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic F μ)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I F x ∩ Ioi σ) a) :
    ∀ᵐ x ∂μ, ∀ s ∈ Ioo (max 0 σ) a, ∀ t ∈ Ioo (max 0 σ) a,
      FastLeaf F.toHomeomorph.toEquiv s x = FastLeaf F.toHomeomorph.toEquiv t x := by
  refine ae_antitone_constant_Ioo (g := fun x t => FastLeaf F.toHomeomorph.toEquiv t x) ?_ ?_
  · intro x s t hst
    simp only [fastLeaf_eq]
    exact SmoothDynamics.FastLeaves.leaf_antitone hst
  · intro p q hp hpq hq
    exact fastLeaf_gap_eq F μ he (max_lt_iff.mp hp).1 (max_lt_iff.mp hp).2 hpq hq hgap

/-- One immersed disk realizes the fast leaf at every positive threshold in
the spectral gap. Its chart and tangent estimates use the fixed reference τ. -/
theorem fastLeaf_gap_uniform {β σ τ a : ℝ} (F : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic F μ)
    (ht : 0 < τ) (hs : σ < τ) (ha : τ < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I F x ∩ Ioi σ) a) :
    ∃ du : ℕ, 0 < du ∧ ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I M β, L.dim = du ∧
      FastDisk I F.toHomeomorph.toEquiv τ x L ∧ ∀ t : ℝ, 0 < t → σ < t → t < a →
        FastLeaf F.toHomeomorph.toEquiv t x = range L.param := by
  obtain ⟨du, hu, hd⟩ := fastLeaf_gap_control F μ he ht hs ha hgap
  refine ⟨du, hu, ?_⟩
  filter_upwards [hd, ae_fastLeaf_gap_constant F μ he hgap] with x hx hconst
  obtain ⟨L, hdim, hL⟩ := hx
  refine ⟨L, hdim, hL, fun t ht' hs' ha' => ?_⟩
  exact (hconst t ⟨max_lt ht' hs', ha'⟩ τ ⟨max_lt ht hs, ha⟩).trans hL.leaf

end InvariantGraphs
