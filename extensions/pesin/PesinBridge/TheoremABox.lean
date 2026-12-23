import PesinBridge.FastBoxConstruction
import PesinBridge.BoxApproximation
import PesinBridge.LocalComparison
import PesinBridge.AtomBound

/-!
# Theorem A with local transverse and tangential estimates

All local estimates concern the base. The graph dynamics need no
holonomy estimates. The dimension bounds are separate.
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
/-- The box, partitions and kernel are constructed from the dynamical data.
One transverse test gives conditional absolute continuity. The tangent
identity and one forward block then imply the density and entropy conclusions. -/
theorem theoremA_box (f : C1PlusHolderDiffeo I(k) M α)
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
      ∃ (b : FastBox μ f.toHomeomorph.toEquiv τ k du) (P : MeasurablePartition M) (B : Type) (_ : MeasurableSpace B)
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
          (PositiveChartVolume μ k → (b.Comparison ∨ b.AverageBound ∨ b.PositiveScales) →
            (∀ᵐ x ∂μ, law μ P.index x ≪ K (P.index x)) ∧
            ∀ ψ : M → ℝ, Measurable ψ →
              (∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
                FastDisk I(k) f.toHomeomorph.toEquiv τ x L ∧
                ∀ u, Real.exp (ψ (L.param u)) = plaqueTransportJacobian I(k) I(k) L.param f u) →
              ForwardHolderBlock μ f.toHomeomorph.toEquiv τ ψ →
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
  obtain ⟨τ, du, hτ, hτa, hdu, hg, P, B, mB, hB, ζ, p, hb, hbn, hu, hun,
      K, hK, hk, hfin, hsup, himpl⟩ :=
    theoremA_density f F μ he hp hs hd hfac hm hφ hid hap ha hvert
  let g := f.toHomeomorph.toEquiv
  have hi : Continuous g.symm := f.toHomeomorph.symm.continuous
  have hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧ FastDisk I(k) g τ x L := by
    filter_upwards [hg] with x hx
    obtain ⟨L, _, hdim, _, hL, _⟩ := hx.2.2.2
    exact ⟨L, hdim, hL⟩
  have hcut := ae_tube_subset_fastLeaf f μ he hτ hτa (hg.mono fun _ h => h.2.1)
  obtain ⟨b⟩ := exists_fast_box f μ hbase hcut
  refine ⟨τ, du, hτ, hτa, hdu, hg, b, P, B, mB, hB, ζ, p, hb, hbn, hu, hun,
    K, hK, hk, hfin, hsup, ?_⟩
  intro hvol htest
  obtain ⟨metric, hmet, hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨metric, hmet.continuous, hmet'⟩
  obtain ⟨L, hL⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    g f.holder.1
  obtain ⟨J, hJ⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    g.symm f.holder_symm.1
  obtain ⟨hac, hdensity⟩ := himpl (b.fastFubini_of_local he hi.measurable hL hvol htest)
  refine ⟨hac, ?_⟩
  intro ψ hψ harea hblock
  exact hdensity ψ (p.volumeJacobian_of_block he hτ hL hJ hcut hk hfin hac hψ hblock
    (ae_fastLeaf_area f μ hψ harea))

end InvariantGraphs
