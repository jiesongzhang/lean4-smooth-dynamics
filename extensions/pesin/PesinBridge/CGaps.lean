import PesinBridge.CGapsChart
import PesinBridge.GapFubini

/-!
# Uniform separation at all sufficiently large times

For a regular center, a small connected set containing it either fits
in a backward tube of rate s, or witnesses a discrepancy of size
exp(-c n) at every large depth for any fixed c > s. We use an adapted
chart cut strictly between s and c. No conditional measures of the
sets or measurable choices of witnesses are needed.
-/

open Filter Topology MeasureTheory Set Bundle Manifold Metric
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {β s c : ℝ}

set_option maxHeartbeats 1600000 in
/-- Separation for a single system at any positive rate with an
exponent above it. No upper bound on the other positive exponents
is required. -/
theorem ae_separation_above_rate (F : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic F μ) (hs : 0 < s) (hsc : s < c)
    (hcut : ∀ᵐ x ∂μ, (exponentsAt I F x ∩ Ioi s).Nonempty) :
    ∀ᵐ z ∂μ, ∃ r > (0 : ℝ), ∀ V : Set M, IsPreconnected V → z ∈ V → V ⊆ ball z r →
      (¬ ∃ R > (0 : ℝ), V ⊆ Tube F.toHomeomorph.toEquiv s R z) →
      ∀ᶠ n : ℕ in atTop, ∃ y ∈ V, Real.exp (-c * n) ≤
        dist (F.toHomeomorph.toEquiv.symm^[n] z) (F.toHomeomorph.toEquiv.symm^[n] y) := by
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g, hg.continuous, hmetric⟩
  obtain ⟨k, rates, _, hr⟩ := exists_ae_lyapunov_spectrum F.toDiffeomorph μ he
  change ∀ᵐ x ∂μ, exponentsAt I F x = range rates at hr
  obtain ⟨x, hx, hc⟩ := (hr.and hcut).exists
  let : Nonempty M := ⟨x⟩
  rw [hx] at hc
  obtain ⟨a, ha, hmin⟩ := ((finite_range rates).inter_of_left (Ioi s)).exists_minimal hc
  have hgap : ∀ᵐ y ∂μ, IsLeast (exponentsAt I F y ∩ Ioi s) a := by
    filter_upwards [hr] with y hy
    rw [hy]
    exact ⟨ha, fun b hb => le_of_not_gt fun h => h.not_ge (hmin hb h.le)⟩
  have hsa : s < a := ha.2
  obtain ⟨τ, hτ, hτ'⟩ := exists_between (lt_min hsc hsa)
  obtain ⟨hτc, hτa⟩ := lt_min_iff.mp hτ'
  obtain ⟨t, ε, hε, _, ht, htrack, hlow, hhigh⟩ :=
    exists_fubini_rates (max_lt (hs.trans hτ) hτ) hτa F.β_pos
  obtain ⟨C⟩ := exists_collaredTangentAtlas I μ
  let J : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨du, ds, _, _, hD⟩ := exists_gap_frames F.toDiffeomorph μ he hsa hgap C.coordinates J
  obtain ⟨D⟩ := hD ε hε
  obtain ⟨K, _, hseq⟩ := D.exists_gap_sequences F.holder F.β_pos F.β_le_one
  have hta : t < a - ε := by linarith
  obtain ⟨δ₀, hδ₀, hcone⟩ := GapSequence.exists_cone_error htrack hta
  obtain ⟨δ, hδ, hd⟩ := exists_between hδ₀
  obtain ⟨hlo, hhi⟩ := hcone δ ⟨hδ, hd⟩
  obtain ⟨B, hB, ρ, _, hρ, htemp, hS⟩ := hseq δ hδ
  have hreg : ∀ᵐ x ∂μ, x ∈ D.data.reg := ae_iff.mpr D.data.measure_reg_compl
  filter_upwards [hreg] with z hz
  let w : D.data.reg := ⟨z, hz⟩
  obtain ⟨S, _, ⟨A⟩⟩ := hS w
  exact A.local_separation hB (hρ w).1 (fun y => (htemp y).2) (by linarith)
    hlo hhi (by linarith [(max_lt_iff.mp htrack).2]) (hlow.trans hτc)

/-- Off-spectrum specialization of the preceding separation statement. -/
theorem ae_gap_separation (F : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic F μ) (hs : 0 < s) (hsc : s < c)
    (hcut : ∀ᵐ x ∂μ, s ∉ exponentsAt I F x ∧ (exponentsAt I F x ∩ Ioi s).Nonempty) :
    ∀ᵐ z ∂μ, ∃ r > (0 : ℝ), ∀ V : Set M, IsPreconnected V → z ∈ V → V ⊆ ball z r →
      (¬ ∃ R > (0 : ℝ), V ⊆ Tube F.toHomeomorph.toEquiv s R z) →
      ∀ᶠ n : ℕ in atTop, ∃ y ∈ V, Real.exp (-c * n) ≤
        dist (F.toHomeomorph.toEquiv.symm^[n] z) (F.toHomeomorph.toEquiv.symm^[n] y) :=
  ae_separation_above_rate F μ he hs hsc (hcut.mono fun _ hx => hx.2)

end InvariantGraphs
