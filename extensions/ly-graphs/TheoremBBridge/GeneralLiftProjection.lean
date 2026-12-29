import TheoremBBridge.GeneralLiftDisks

/-!
# Projection theorem with intrinsic spectral hypotheses

The submersion is given by smoothness and surjectivity of the differential.
Almost everywhere, a is a positive base exponent strictly above every
vertical exponent. Neither a multiplicity table nor a leaf is an input.
-/

open Filter MeasureTheory Set Bundle Manifold Module
open scoped ContDiff Manifold
open SmoothDynamics SmoothDynamics.Pesin SmoothDynamics.Frame
open RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {α β a : ℝ} {proj : N → M}

private theorem least_of_ranks {s : Set ℝ} {m : ℝ → ℕ} {τ : ℝ}
    (h : ∀ i, i ∈ s ↔ 0 < m i) (hg : RankGap m τ a) :
    IsLeast (s ∩ Ioi τ) a :=
  ⟨⟨(h a).mpr hg.2.1, hg.1⟩, fun i hi => hg.2.2 i hi.2 ((h i).mp hi.1)⟩

set_option maxHeartbeats 1800000 in
/-- Projection of the fast disk at a typical point of the extension. The common
cut lies below a and above all vertical exponents. The two parametrizations
come with a tangent decay test and the projection is locally invertible in
the leaf coordinates with Hölder differential in both directions. -/
theorem factor_projection_of_submersion (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (ν : Measure N) [IsProbabilityMeasure ν]
    (he : Ergodic F ν) (hmp : MeasurePreserving proj ν μ)
    (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂ν, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj x, b < a) :
    ∃ (σ τ : ℝ) (du : ℕ), 0 < σ ∧ σ < τ ∧ τ < a ∧ 0 < du ∧
      (∀ᵐ y ∂μ, IsLeast (exponentsAt I(k) f y ∩ Ioi σ) a) ∧ ∀ᵐ x ∂ν,
      (∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj x, b < σ) ∧
      IsLeast (exponentsAt I(d) F x ∩ Ioi σ) a ∧
      ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
        L.dim = du ∧ P.dim = du ∧ FastDisk I(k) f.toHomeomorph.toEquiv τ (proj x) L ∧
        FastDisk I(d) F.toHomeomorph.toEquiv τ x P ∧ DiskProjection proj P L := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  let u := Frame.choose d N
  let l := Frame.choose k M
  let T := F.toHomeomorph.toMeasurableEquiv
  have hT : Ergodic T ν := he
  let S := F.toHomeomorph.toEquiv
  let s := f.toHomeomorph.toEquiv
  have hF : ContMDiff I(d) I(d) 1 S := F.holder.1
  have hFi : ContMDiff I(d) I(d) 1 S.symm := F.holder_symm.1
  have hf : ContMDiff I(k) I(k) 1 s := f.holder.1
  have hfi : ContMDiff I(k) I(k) 1 s.symm := f.holder_symm.1
  have hobs : Function.Semiconj id T S := fun _ => rfl
  have hbase := hmp.ergodic_of_ergodic_semiconj he f.toHomeomorph.continuous.measurable hfac
  obtain ⟨mF, m, b, hb, hspec⟩ :=
    spectrum_with_frames u l hT hF hFi hf hfi (hp.of_le (by simp)) hs hd hfac measurable_id hobs
  have hsupport : ∀ᵐ x ∂ν, (∀ i, i ∈ exponentsAt I(k) f (proj x) ↔ 0 < m i) ∧
      (∀ i, i ∈ exponentsAt I(d) F x ↔ 0 < mF i) := by
    filter_upwards [hspec, ae_rank_support u hT hF hFi measurable_id hobs,
      ae_rank_support l hT hf hfi hmp.measurable hfac] with x hx hU hV
    obtain ⟨U, V, hu, hv, hdim, _⟩ := hx.1
    constructor
    · intro i
      rw [← (hdim i).2]
      exact hV V hv i
    · intro i
      rw [← (hdim i).1]
      exact hU U hu i
  obtain ⟨_, rates, _, heq⟩ := exists_ae_lyapunov_spectrum f.toDiffeomorph μ hbase
  change ∀ᵐ y ∂μ, exponentsAt I(k) f y = range rates at heq
  obtain ⟨y, hy, hv, ⟨h₁, hy'⟩, h₂⟩ :=
    (hspec.and (hvert.and ((hmp.quasiMeasurePreserving.ae (ha.and heq)).and hsupport))).exists
  have hba := hv b hy.2.1
  obtain ⟨⟨K, hK⟩, hreg⟩ := smooth_factor F.β_le_one hp
  obtain ⟨σ, τ, hσ, hστ, hta, hr, hr', du, _, hdu, _, hL⟩ :=
    paired_factor_disks f F ν he hK hfac (mF := mF) (m := m) (hspec.mono fun _ h => h.1)
      hb ((h₂.1 a).mp h₁) hap hba
  refine ⟨σ, τ, du, (le_max_left _ _).trans_lt hσ, hστ, hta, hdu, ?_, ?_⟩
  · filter_upwards [heq] with z hz
    rw [hz, ← hy']
    exact least_of_ranks h₂.1 hr
  filter_upwards [hspec, hsupport, hL] with z hz hsup hl
  obtain ⟨L, P, hd', _, hL', hP, _, hbij⟩ := hl
  have hproj := diskProjection_of_tangent hP hL' hK hfac rfl F.β_pos F.β_le_one hreg hbij
  exact ⟨fun _ h => (hz.2.2 h).trans_lt ((le_max_right _ _).trans_lt hσ),
    least_of_ranks hsup.2 hr', L, P, hd', hproj.dim_eq.trans hd', hL', hP, hproj⟩

end InvariantGraphs
