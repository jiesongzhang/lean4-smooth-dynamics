import PesinBridge.Submersion
import PesinBridge.Uniform

/-!
# Simultaneous fast leaves along an invariant graph

One pair of disks and one projection suffice throughout an open interval
below the chosen exponent. The graph measure sees the same spectral gap as
the observation because the measurable section is a measurable embedding.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Frame RenormalisationCLT.Pesin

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

set_option maxHeartbeats 900000 in
/-- Uniform projection for an invariant measurable section of a smooth
submersion. Both disks use the same reference rate τ for the chart estimates,
and their ranges realize all fast sets with cutoff in the common gap. -/
theorem uniform_projection_of_submersion (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) {φ : M → N} (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Measurable φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂μ, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < a) :
    ∃ (σ τ : ℝ) (du : ℕ), 0 < σ ∧ σ < τ ∧ τ < a ∧ 0 < du ∧ ∀ᵐ x ∂μ,
      (∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < σ) ∧
      IsLeast (exponentsAt I(k) f x ∩ Ioi σ) a ∧
      IsLeast (exponentsAt I(d) F (φ x) ∩ Ioi σ) a ∧
      ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
        L.dim = du ∧ P.dim = du ∧ FastDisk I(k) f.toHomeomorph.toEquiv τ x L ∧
        FastDisk I(d) F.toHomeomorph.toEquiv τ (φ x) P ∧ DiskProjection proj P L ∧
        ∀ t ∈ Ioo σ a, FastLeaf f.toHomeomorph.toEquiv t x = range L.param ∧
          FastLeaf F.toHomeomorph.toEquiv t (φ x) = range P.param := by
  obtain ⟨σ, τ, du, hσ, hστ, hτa, hdu, hpair⟩ :=
    fast_projection_of_submersion f F μ he hp hs hd hfac hm hφ hid hap ha hvert
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm, rfl⟩
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he' : Ergodic F (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  have hgap : ∀ᵐ z ∂μ.map φ, IsLeast (exponentsAt I(d) F z ∩ Ioi σ) a :=
    (hm.measurableEmbedding hid.injective).ae_map_iff.mpr (hpair.mono fun _ h => h.2.2.1)
  have hup := ae_of_ae_map hm.aemeasurable (ae_fastLeaf_gap_constant F (μ.map φ) he' hgap)
  have hdown := ae_fastLeaf_gap_constant f μ he (hpair.mono fun _ h => h.2.1)
  rw [max_eq_right hσ.le] at hup hdown
  refine ⟨σ, τ, du, hσ, hστ, hτa, hdu, ?_⟩
  filter_upwards [hpair, hdown, hup] with x hx hd' hu'
  obtain ⟨hv, hl, hu, L, P, hdim, hdim', hL, hP, hproj⟩ := hx
  refine ⟨hv, hl, hu, L, P, hdim, hdim', hL, hP, hproj, fun t ht => ?_⟩
  exact ⟨(hd' t ht τ ⟨hστ, hτa⟩).trans hL.leaf, (hu' t ht τ ⟨hστ, hτa⟩).trans hP.leaf⟩

end InvariantGraphs
