import PesinBridge.TheoremAPartitions
import PesinBridge.FubiniAtoms
import PesinBridge.FastArea

/-!
# Theorem A up to the leafwise Fubini and Jacobian inputs

The spectral cut, both partitions and the Hausdorff reference kernel
are constructed before either input is supplied. Under these two
geometric inputs, we obtain the conditional density, the partial entropy
formula on the base, and the graph loss dichotomy for the same pair.
The positive-loss dimension estimate is a separate problem.
-/

open ProbabilityTheory SmoothDynamics.ConditionalPlaques
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
open scoped MeasureTheory
open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin SmoothDynamics.Frame RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  {α β : ℝ} {proj : N → M} {φ : M → N}

variable [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {a : ℝ}

set_option maxHeartbeats 2300000 in
/-- No label, reference kernel, entropy value or conditional law is an input. -/
theorem theoremA_density (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂μ, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < a) :
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
    ∃ (τ : ℝ) (du : ℕ), 0 < τ ∧ τ < a ∧ 0 < du ∧ (∀ᵐ x ∂μ,
      (∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < τ) ∧
      IsLeast (exponentsAt I(k) f x ∩ Ici τ) a ∧
      IsLeast (exponentsAt I(d) F (φ x) ∩ Ici τ) a ∧
      FastPairAt d k α β f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv proj φ τ du x) ∧
      ∃ (P : MeasurablePartition M) (B : Type) (_ : MeasurableSpace B)
          (_ : StandardBorelSpace B) (ζ : N → B),
        FastAtoms μ f.toHomeomorph.toEquiv τ P ∧
        IncreasingSubordinate μ f.toHomeomorph.toEquiv τ P.index ∧
        NameGenerates μ f.toHomeomorph.toEquiv P.index ∧
        IncreasingSubordinate (μ.map φ) F.toHomeomorph.toEquiv τ ζ ∧
        NameGenerates (μ.map φ) F.toHomeomorph.toEquiv ζ ∧
        ∃ K : Kernel (ℕ → Bool) M, IsSFiniteKernel K ∧
          (∀ᵐ x ∂μ, K (P.index x) = (μH[(du : ℝ)] : Measure M).restrict (P.atom x)) ∧
          (∀ᵐ x ∂μ, K (P.index x) univ ≠ ⊤) ∧
          (∀ᵐ x ∂μ, TubeSupport f.toHomeomorph.toEquiv τ x (K (P.index x))) ∧
          (FastFubini μ f.toHomeomorph.toEquiv τ du →
            (∀ᵐ x ∂μ, law μ P.index x ≪ K (P.index x)) ∧
            ∀ ψ : M → ℝ, VolumeJacobian μ f.toHomeomorph.toEquiv τ du ψ →
              (∀ᵐ x ∂μ, law μ P.index x =
                normalizeReference (weightedLeaf f.toHomeomorph.toEquiv P K ψ x)) ∧
              (∀ᵐ x ∂μ, K (P.index x) ≪ law μ P.index x) ∧
              BasePartition μ f.toHomeomorph.toEquiv τ P.index ∧
              stepRate μ f.toHomeomorph.toEquiv P.index = (∫ x, ψ x ∂μ) ∧
              HasFastEntropy μ f.toHomeomorph.toEquiv τ (∫ x, ψ x ∂μ) ∧
              HasFastEntropy (μ.map φ) F.toHomeomorph.toEquiv τ
                (stepRate (μ.map φ) F.toHomeomorph.toEquiv ζ) ∧
              LossDichotomy μ (μ.map φ) f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv
                proj φ τ P.index ζ) := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  obtain ⟨τ, du, hτ, hτa, hdu, hg, P, B, mB, hB, ζ, p, hb, hbn, hu, hun, hloss⟩ :=
    theoremA_partitions f F μ he hp hs hd hfac hm hφ hid hap ha hvert
  let g := f.toHomeomorph.toEquiv
  have hc : Continuous g := f.toHomeomorph.continuous
  have hi : Continuous g.symm := f.toHomeomorph.symm.continuous
  have hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧ FastDisk I(k) g τ x L := by
    filter_upwards [hg] with x hx
    obtain ⟨L, _, hdim, _, hL, _⟩ := hx.2.2.2
    exact ⟨L, hdim, hL⟩
  have hcut := ae_tube_subset_fastLeaf f μ he hτ hτa (hg.mono fun _ h => h.2.1)
  obtain ⟨K, hK, hk, hfin, hcar, hsup⟩ := FastAtoms.reference f μ he hτ hdu hbase p
  refine ⟨τ, du, hτ, hτa, hdu, hg, P, B, mB, hB, ζ, p, hb, hbn, hu, hun, K, hK, hk,
    hfin, hsup, ?_⟩
  intro hfu
  have hac := hfu.law_ac p hk
  refine ⟨?_, ?_⟩
  · filter_upwards [hk, hac, ae_same_label (μ := μ) P.measurable_index] with x hx h hmem
    rw [hx]
    have h' := h.restrict (P.atom x)
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h'
  intro ψ hj
  have j := hj.on_atoms p he.toMeasurePreserving hcut hk hfin hcar hsup hac
  have q := j.base p he hc hi.measurable hτ hj.integrable hcut
  have hrate := (j.entropy p he hc hi.measurable hτ hj.integrable).2
  have loss := hloss q
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm.measurable, rfl⟩
  have he' : Ergodic F.toHomeomorph.toEquiv (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  obtain ⟨h0, h1⟩ := loss.intrinsic q he.toMeasurePreserving he'.toMeasurePreserving
    hi F.toHomeomorph.symm.continuous hτ
  rw [hrate] at h0
  exact ⟨j.density p he hc hi.measurable hτ, j.reverse_ac p he hc hi.measurable hτ,
    q, hrate, h0, h1, loss⟩

end InvariantGraphs
