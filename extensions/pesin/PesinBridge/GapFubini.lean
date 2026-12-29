import PesinBridge.FrameDimension
import PesinBridge.TubeLeaf
import PesinBridge.FrameFubini

/-!
# Fast Fubini from a spectral gap

Pick an intermediate tracking rate and a frame tolerance inside the
gap. The intrinsic disk identifies the dimension of the chosen frame.
-/

open Filter Topology Set MeasureTheory Bundle Manifold
open scoped ContDiff Manifold MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado
open RenormalisationCLT.PesinUnstable.Charts

namespace InvariantGraphs

local notation "I(" d ")" => 𝓘(ℝ, Eu d)

variable {α τ a : ℝ}

/-- Choose enough room for both the tempered chart radii and the
physical tracking rate. -/
theorem exists_fubini_rates {σ : ℝ} (hσ : max 0 σ < τ) (ha : τ < a) (hα : 0 < α) :
    ∃ t ε : ℝ, 0 < ε ∧ 0 ≤ ε / (α / 2) ∧ ε / (α / 2) + ε ≤ t ∧
      max 0 (σ + ε) < t ∧ t + ε < τ ∧ τ < a - ε := by
  obtain ⟨t, ht, hτ⟩ := exists_between hσ
  obtain ⟨ht₀, hst⟩ := max_lt_iff.mp ht
  have hc : ContinuousAt (fun e : ℝ => e / (α / 2) + e) 0 :=
    (continuousAt_id.div_const _).add continuousAt_id
  have h₁ : ∀ᶠ e : ℝ in 𝓝 0, e / (α / 2) + e < t :=
    hc.eventually_lt_const (by simpa using ht₀)
  have h₂ : ∀ᶠ e : ℝ in 𝓝 0, e < min (t - σ) (min (τ - t) (a - τ)) :=
    gt_mem_nhds (lt_min (sub_pos.mpr hst) (lt_min (sub_pos.mpr hτ) (sub_pos.mpr ha)))
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨ε, hε, hsmall, hgap⟩ :=
    (hpos.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  simp only [lt_min_iff] at hgap
  exact ⟨t, ε, hε, by positivity, hsmall.le, max_lt ht₀ (by linarith [hgap.1]),
    by linarith [hgap.2.1], by linarith [hgap.2.2]⟩

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Eu k) M]
  [MeasurableSpace M]
  [IsManifold I(k) ∞ M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I(k) x)]
  [IsContMDiffRiemannianBundle I(k) ∞ (Eu k) (fun x : M ↦ TangentSpace I(k) x)]
  [IsRiemannianManifold I(k) M]

set_option maxHeartbeats 1800000 in
/-- Absolute continuity with respect to ambient volume yields the fast
Fubini property at an intrinsic positive spectral cut. -/
theorem fastFubini_of_gap (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (hτ : 0 < τ) (hτa : τ < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici τ) a)
    (hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv τ x L)
    (hcut : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f.toHomeomorph.toEquiv τ R x ⊆
      FastLeaf f.toHomeomorph.toEquiv τ x)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M)) :
    FastFubini μ f.toHomeomorph.toEquiv τ du := by
  obtain ⟨σ, hσ, hgap⟩ := exists_gap_below_cut f μ he hτ hτa hg
  obtain ⟨t, ε, hε, hη, ht, htrack, hs, ha⟩ :=
    exists_fubini_rates (max_lt hτ hσ) hτa f.β_pos
  have hlo : σ + 2 * ε ≤ τ := by linarith [(le_max_right _ _).trans_lt htrack]
  obtain ⟨g, hgm, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ (Eu k) (fun x : M ↦ TangentSpace I(k) x)).exists_contMDiff
  let : IsContinuousRiemannianBundle (Eu k) (fun x : M ↦ TangentSpace I(k) x) :=
    ⟨g, hgm.continuous, hmetric⟩
  obtain ⟨x₀, _⟩ := hbase.exists
  let : Nonempty M := ⟨x₀⟩
  obtain ⟨C⟩ := exists_collaredTangentAtlas I(k) μ
  let J := ContinuousLinearEquiv.refl ℝ (Eu k)
  obtain ⟨u, v, _, hdim, hD⟩ :=
    exists_gap_frames f.toDiffeomorph μ he (hσ.trans hτa) hgap C.coordinates J
  obtain ⟨D⟩ := hD ε hε
  have hreg : ∀ᵐ x ∂μ, x ∈ D.data.reg := ae_iff.mpr D.data.measure_reg_compl
  have hu : u = du := by
    obtain ⟨x, hx, L, hL, hd⟩ := (hreg.and hbase).exists
    exact (hd.dim_eq_frame D hlo ha ⟨x, hx⟩).symm.trans hL
  subst u
  have hv : v = k - du := by omega
  subst v
  exact fastFubini_of_frames f μ he D hbase hcut hvol hε hη ht htrack hs ha

end InvariantGraphs
